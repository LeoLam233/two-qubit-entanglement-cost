#!/usr/bin/env python3
"""Optional, read-only check of an EC2 dependency stage.

Rebuild the pinned Mathlib cache key calculator independently, from original
source ZIPs, with an empty LEAN_PATH. Compare the source-derived import map
to the lock and compare the imported QuantumInfo files to their build digests.
This is a provenance check and does not recompile the project itself.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
sys.dont_write_bytecode=True
import verify as v

def run(cmd,cwd,env):
    print('+',' '.join(str(x) for x in cmd[:3]),flush=True)
    r=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True)
    if r.returncode:
        print(r.stdout[-1800:]);print(r.stderr[-1800:])
        raise SystemExit(r.returncode)
    return r.stdout

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stage',type=Path,required=True,help='folder containing downloads/*.zip')
    parser.add_argument('--inputs',type=Path,default=v.ROOT/'evidence/accepted/inputs.json')
    args=parser.parse_args()
    src=args.stage.resolve()/'downloads'
    lock={n:(digest,url) for n,digest,url in
        (l.split() for l in (v.PROV/'sources.lock').read_text().splitlines())}
    pins=json.loads((v.ROOT/'lake-manifest.json').read_text())['packages']
    v.require(set(lock)=={r['name'] for r in pins},'package inventory')
    with tempfile.TemporaryDirectory(prefix='EC2-source-') as td:
        work=Path(td)
        pk=work/'packages';build=work/'olean';build.mkdir()
        for r in pins:
            n=r['name'];rev=r['rev'];p=src/(n+'.zip')
            url=r['url'].removesuffix('.git').replace('github.com','codeload.github.com')+'/zip/'+rev
            v.require((v.sha(p),url)==lock[n],n+' source')
            v.unpack(p,pk/n,rev)
        print('Original pinned source ZIPs checked:',len(pins),flush=True)
        phys={n:v0['sha256'] for n,v0 in json.loads(args.inputs.read_text()).items()
              if n.startswith('QuantumInfo.')}
        v.require(len(phys)==52,'QuantumInfo coverage')
        for m,h in phys.items():
            v.require(v.sha(pk/'Physlib'/(m.replace('.','/')+'.lean'))==h,m+' source')
        print('Physlib source files matched to compiler input log:',len(phys),flush=True)
        env=os.environ.copy()
        for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_EXTRA_PATH'):env.pop(k,None)
        env.update(LEAN_PATH=str(build),LEAN_SRC_PATH=os.pathsep.join(map(str,sorted(pk.iterdir()))),
                   LEAN_NUM_THREADS='2',ELAN_TOOLCHAIN=v.VERSION,
                   MATHLIB_CACHE_DIR=str(work/'cache'),XDG_CACHE_HOME=str(work/'home-cache'))
        ver=run(['lean','--version'],work,env)
        v.require(v.COMMIT in ver,'compiler commit')
        print(ver.strip(),flush=True)
        for pkg,m in [('batteries','Batteries.Tactic.OpenPrivate'),('mathlib','Cache.Lean'),
                      ('mathlib','Cache.IO'),('mathlib','Cache.Hashing')]:
            name=m.replace('.','/')
            out=build/(name+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
            run(['lean','-j2',name+'.lean','-o',str(out)],pk/pkg,env)
        roots=(v.PROV/'cache-roots.txt').read_text().split()
        for n in roots:v.require(re.fullmatch(r'[A-Za-z0-9_.]+',n),'invalid root')
        raw=run(['lean','--run','scripts/CacheHashes.lean',*roots],v.ROOT,env)
        rows=[l.split() for l in raw.splitlines() if re.fullmatch(r'\S+ [0-9a-f]{16}\.ltar',l)]
        expected={n:r[0] for n,r in v.cache_rows().items()}
        v.require(len(rows)==len(expected) and dict(rows)==expected,'derived cache keys differ')
        canonical=''.join(f'{m} {key}\n' for m,key in sorted(rows))
        print('Requested imports:',len(roots))
        print('Reconstructed archive keys from pinned source:',len(rows),'/',len(expected),'matched')
        print('Sorted name/key pairs SHA256:',hashlib.sha256(canonical.encode()).hexdigest())
        print('Source/cache provenance check OK.')

if __name__=='__main__':main()
