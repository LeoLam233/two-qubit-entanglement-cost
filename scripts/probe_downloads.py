"""Smoke-test fresh unauthenticated dependency staging for all pinned archives,
and one representative archive from each of the eight official cache roots.
Does not run Lean build or change any project files or existing stage.
"""
from pathlib import Path
import tempfile,sys,os,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify as v
def main():
    with tempfile.TemporaryDirectory(prefix='EC2-network-') as td:
        work=Path(td)
        pkg=work/'packages';dl=work/'downloads';pkg.mkdir();dl.mkdir()
        paths={'QuantumInfo':work/'physlib'}
        env=os.environ.copy()
        pins=v.sources(pkg,dl,False,paths,v.ROOT)
        for k,r in sorted(pins.items()):print('SOURCE_OK',k,r,v.sha(dl/(k+'.zip')),flush=True)
        rows=v.cache_rows();lock=json.loads((v.PROV/'artifacts.lock.json').read_text())
        sample={next(n for n in rows if n.startswith(prefix+'.')): prefix for prefix in sorted(v.OUTPUTS)}
        v.bootstrap(pkg,dl,{k:rows[k] for k in sample},env,3)
        for n,prefix in sample.items():
            path=pkg/v.OUTPUTS[prefix]/'.lake/build/lib/lean'/n.replace('.','/')
            for ext,d in lock[n].items():v.require(v.sha(Path(str(path)+ext))==d,'payload '+n+ext)
            print('SAMPLE_CACHE_OK',n,rows[n][0],rows[n][1],len(lock[n]),'payloads')
        print('SAMPLE_ONLY',len(pins),'source ZIPs,',len(sample),'/',len(rows),'cache archives,',4*len(sample),'library payloads; no project output.')
if __name__=='__main__':main()
