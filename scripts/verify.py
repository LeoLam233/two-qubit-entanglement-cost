#!/usr/bin/env python3
"""Clean, pinned EC2 verifier. Python 3.10+, Lean v4.35.0 x86_64 Linux.
No checkout, settings file, or existing project build is modified. A new output
directory is mandatory. See docs/VERIFICATION.md for dependency caching and replay.
"""
from __future__ import annotations
import argparse, concurrent.futures as cf, datetime as dt, hashlib, json, os, re
from pathlib import Path
import shutil, subprocess, sys, time, zipfile

ROOT=Path(__file__).resolve().parents[1]
PROV=ROOT/'provenance'
VERSION='leanprover/lean4:v4.35.0'
COMMIT='eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
OUTPUTS={'Aesop':'aesop','Batteries':'batteries','ImportGraph':'importGraph',
         'LeanSearchClient':'LeanSearchClient','Mathlib':'mathlib','Plausible':'plausible',
         'ProofWidgets':'proofwidgets','Qq':'Qq'}
ALLOW={'propext','Classical.choice','Quot.sound'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def require(x,msg):
    if not x:raise RuntimeError(msg)
def utc():return dt.datetime.now(dt.timezone.utc).isoformat()
def write_json(p,v):
    p.write_text(json.dumps(v,ensure_ascii=False,sort_keys=True,indent=2)+'\n',encoding='utf-8')
def cmd_logged(cmd,log,cwd,env):
    print('+',' '.join(cmd),flush=True)
    with log.open('w',encoding='utf-8') as f:
        print('Command:',*cmd,file=f)
        print('Started UTC:',utc(),file=f,flush=True)
        t=time.monotonic()
        run=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT)
        print('\nExit code:',run.returncode,file=f)
        print('Duration seconds:',round(time.monotonic()-t,3),file=f)
        print('Ended UTC:',utc(),file=f)
    if run.returncode:
        print(log.read_text()[-5000:])
        raise RuntimeError(str(cmd)+' failed')
    return log.read_text()
def download(url,p,digest):
    subprocess.run(['curl','--fail','--location','--silent','--show-error','--retry','3',
                    '--connect-timeout','25','--max-time','300',url,'-o',str(p)],check=True)
    require(sha(p)==digest,'archive digest: '+str(p.name))
def unpack(src,dest,rev):
    dest.mkdir(parents=True,exist_ok=False)
    with zipfile.ZipFile(src) as z:
        top=z.namelist()[0].split('/')[0]+'/'
        require(top.endswith(rev+'/'),'wrong revision directory')
        for f in z.infolist():
            require(f.filename.startswith(top),'unexpected ZIP path')
            if f.is_dir():continue
            path=dest/f.filename[len(top):]
            require(path.resolve().is_relative_to(dest.resolve()),'unsafe archive path')
            path.parent.mkdir(exist_ok=True,parents=True)
            path.write_bytes(z.read(f))

def sources(pkg,downloads,existing,paths,project):
    pins=json.loads((project/'lake-manifest.json').read_text())['packages']
    lock={n:(digest,url) for n,digest,url in
          (l.split() for l in (PROV/'sources.lock').read_text().splitlines())}
    require(set(lock)=={v['name'] for v in pins},'source lock set')
    for x in pins:
        name=x['name']; rev=x['rev']; archive=downloads/(name+'.zip')
        url=x['url'].removesuffix('.git').replace('github.com','codeload.github.com')+'/zip/'+rev
        require(x['type']=='git' and url==lock[name][1] and rev in url,name+' pin')
        if not existing:download(url,archive,lock[name][0])
        require(sha(archive)==lock[name][0],name+' archive')
        if name=='Physlib':
            unpack(archive,paths['QuantumInfo'],rev)
        elif not existing:
            unpack(archive,pkg/name,rev)
    return {v['name']:v['rev'] for v in pins}

def cache_rows():
    rows={}
    for row in (PROV/'official-cache.tsv').read_text().splitlines():
        status,n,archive,digest,url=row.split('\t')
        require(status=='ok' and n not in rows and n.split('.')[0] in OUTPUTS,'bad cache entry '+n)
        require(re.fullmatch(r'[0-9a-f]{16}\.ltar',archive) and re.fullmatch(r'[0-9a-f]{64}',digest),'malformed cache record')
        rows[n]=(archive,digest,url)
    return rows

def bootstrap(pkg,downloads,rows,env,workers):
    base=pkg/'mathlib'
    nested=base/'.lake'/'packages';nested.mkdir(exist_ok=True,parents=True)
    for n in sorted(set(OUTPUTS.values())-{'mathlib'}):
        (nested/n).symlink_to(pkg/n,target_is_directory=True)
    def get(row):
        f,digest,source=row
        dest=downloads/f
        for domain in dict.fromkeys([source,'https://cache.mathlib.org/mathlib4-master/f/',
                         'https://lakecache.blob.core.windows.net/mathlib4-master/f/']):
            try:download(domain+f,dest,digest);return str(dest)
            except subprocess.CalledProcessError:continue
        raise RuntimeError('Could not fetch '+f)
    entries=list(rows.values())
    with cf.ThreadPoolExecutor(max_workers=workers) as pool:
        for i in range(0,len(entries),96):
            files=list(pool.map(get,entries[i:i+96]))
            subprocess.run(['leantar','-f','-x','-j','-'],cwd=base,env=env,check=True,
                           input=json.dumps(files).encode())
            print('Official archives unpacked',i+len(files),'/',len(entries),flush=True)

def cache_check(pkg,rows):
    lock=json.loads((PROV/'artifacts.lock.json').read_text())
    require(set(lock)==set(rows),'cache inventory')
    def check(n):
        base=pkg/OUTPUTS[n.split('.')[0]]/'.lake/build/lib/lean'/n.replace('.','/')
        require(set(lock[n])=={'.olean','.olean.private','.olean.server','.ir'},n+' lock shape')
        for e,d in lock[n].items():
            require(sha(Path(str(base)+e))==d,'cached payload '+n+e)
    with cf.ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(check,lock))
    print('Verified',len(lock),'official cached modules (4 payload hashes per module)',flush=True)
    return len(lock)

def original_check(project):
    meta=json.loads((PROV/'opening.json').read_text())
    archive=PROV/('upstream-'+meta['commit']+'.zip')
    require(sha(archive)==meta['zip_sha256'],'baseline archive')
    with zipfile.ZipFile(archive) as z:
        require(z.testzip() is None,'baseline CRC')
        files={i.filename.split('/',1)[1]:hashlib.sha256(z.read(i)).hexdigest()
               for i in z.infolist() if not i.is_dir()}
    require(meta['upstream_files']==files,'baseline content')
    selected=[p for p in files if p.startswith(('EC2/','manuscript/','evidence/')) or
              p in ('lean-toolchain','lake-manifest.json','lakefile.toml','LICENSE','LICENSE-CONTENT.md','CITATION.cff')]
    current={name:h for h,name in (line.split('  ',1) for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines())}
    for name in selected:
        expected=current[name] if name.startswith('manuscript/') else files[name]
        require(sha(project/name)==expected,'file digest '+name)
    require((project/'lean-toolchain').read_text().strip()==VERSION,'wrong pinned Lean')
    return {'commit':meta['commit'],'archive':sha(archive),'baseline_files':len(files),
            'unmodified_checked':sum(not p.startswith('manuscript/') for p in selected),
            'manuscript':{p:current[p] for p in selected if p.startswith('manuscript/')}}

def module_graph(paths):
    imports=re.compile(r'^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)',re.M)
    files={};edges={}
    def visit(n):
        if n in files:return
        base=paths[n.split('.')[0]]
        src=base/(n.replace('.','/')+'.lean')
        files[n]=src
        imps=imports.findall(re.sub(r'/-.*?-/','',src.read_text(),flags=re.S))
        edges[n]={i for i in imps if i.split('.')[0] in paths}
        for dep in sorted(edges[n]):visit(dep)
    visit('EC2')
    imported=set(files)
    for p in sorted((paths['EC2']/'EC2').glob('*.lean')):visit('EC2.'+p.stem)
    require(set(files)-imported=={'EC2.ConcurrenceAxiomCheck','EC2.EntropyAxiomCheck'},
            'unexpected files outside EC2 import closure')
    return files,edges,imported

def hygiene(srcs):
    bad=[]
    for m,p in srcs.items():
        if not m.startswith('EC2'):continue
        text=re.sub(r'/-.*?-/','',p.read_text(),flags=re.S)
        for l in text.splitlines():
            line=l.split('--',1)[0]
            if re.search(r'\b(axiom|sorryAx|sorry|admit|opaque|unsafe|native_decide|implemented_by|run_cmd|run_tac|extern)\b|#eval\b|set_option\s+debug\.',line):
                bad.append(m+': '+line)
    require(not bad,'review source hygiene: '+str(bad))

def compile_clean(paths,lib,logs,env,jobs):
    srcs,deps,imported=module_graph(paths)
    hygiene(srcs)
    write_json(logs/'inputs.json',{str(m):{'sha256':sha(p),'deps':sorted(deps[m]),'root_closure':m in imported}
                                  for m,p in sorted(srcs.items())})
    require(not lib.exists(),'nonempty build')
    lib.mkdir(parents=True)
    per=logs/'modules';per.mkdir()
    def compile_module(m):
        src=srcs[m];cwd=paths[m.split('.')[0]]
        dst=lib/(m.replace('.','/')+'.olean');dst.parent.mkdir(exist_ok=True,parents=True)
        cmd=['lean','-j2','-o',os.path.relpath(dst,cwd),str(src.relative_to(cwd))]
        t=time.monotonic()
        with (per/(m+'.log')).open('w',encoding='utf-8') as out:
            print('+',*cmd,file=out,flush=True)
            child=subprocess.run(cmd,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT)
            print('Exit code:',child.returncode,file=out)
        require(child.returncode==0 and dst.is_file(),'build failed; see modules/'+m+'.log')
        return round(time.monotonic()-t,3)
    todo=set(srcs);pending={};done=set()
    with (logs/'build.log').open('w') as out,cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        print('Clean: empty common .olean output; project and imported Physlib modules compiled from pinned source.',file=out)
        print('Started:',utc(),file=out,flush=True)
        while todo or pending:
            ready=sorted(m for m in todo if deps[m]<=done)
            for m in ready[:jobs-len(pending)]:
                pending[pool.submit(compile_module,m)]=m
                todo.remove(m)
            require(bool(pending),'dependency cycle')
            for fut in cf.wait(pending,return_when=cf.FIRST_COMPLETED).done:
                m=pending.pop(fut);elapsed=fut.result();done.add(m)
                print('OK',m,elapsed,'seconds',file=out,flush=True)
                if len(done)%10==0:print('Built',len(done),'/',len(srcs),flush=True)
        print('Finished:',utc(),'exit=0',file=out)
    require(len(done)==len(srcs),'incomplete build')
    return {'built':len(done),'physlib':sum(m.startswith('QuantumInfo.') for m in done),
            'ec2':sum(m.startswith('EC2') for m in done),'ec2_root_closure':sum(m.startswith('EC2') for m in imported)}

def parse_axioms(s):
    results={}
    for n,v in re.findall(r"'([^\n]+)' depends on axioms:\s*\[([^\]]*)\]",s):
        names=set(x.strip() for x in v.split(',') if x.strip())
        require(names<=ALLOW, 'unapproved axiom in '+n+': '+str(names-ALLOW))
        results[n]=sorted(names)
    for n in re.findall(r"'([^\n]+)' does not depend on any axioms",s):results[n]=[]
    require('sorryAx' not in s,'sorryAx')
    return results

def inspect_graph(s,selected,public,logs):
    nodes={};compiler=set();seen=set();total=None
    for l in s.splitlines():
        if l.startswith('constant\t'):
            _,mod,kind,n,status,edges=l.split('\t')
            require(n not in nodes and kind not in ('axiom','opaque') and status in ('safe','compiler'),'node '+n)
            if status=='compiler':compiler.add(n)
            nodes[n]={'module':mod,'kind':kind,'status':status,
                      'uses':sorted(edges.split(',')) if edges else []}
        elif l.startswith('total\t'):total=list(map(int,l.split('\t')[1:]))
        elif l.startswith('dependency-axiom\t'):seen.add(l.split('\t')[1])
    require(seen==ALLOW and total and len(total)==3 and total[0]==len(nodes),'declaration audit')
    require(compiler=={'EC2.'+x+'._unsafe_rec' for x in ['QCopies','qCopiesNonempty','qCopiesFintype',
                   'qCopiesDecidableEq','qubitTensorPowerSucc']},'unexpected compiler auxiliary')
    require(total[1]==sum(c['kind']=='theorem' for c in nodes.values()),'theorem totals')
    require(all(n in nodes and nodes[n]['kind']=='theorem' for n in public),'public theorem origin')
    for n,v in nodes.items():
        require(set(v['uses'])<=nodes.keys(),'broken project edges from '+n)
        if n not in compiler:require(not compiler.intersection(v['uses']),'unsafe project edge '+n)
    def closure(n):
        visited=set();todo=[n]
        while todo:
            k=todo.pop()
            if k in visited:continue
            visited.add(k);todo.extend(nodes[k]['uses'])
        return sorted(visited)
    write_json(logs/'project-edges.json',nodes)
    write_json(logs/'selected-project-closure.json',{n:closure(n) for n in selected})
    return {'project_constants':total[0],'theorem_constants':total[1],
            'safe_project_starts':len(nodes)-len(compiler),'compiler_only':sorted(compiler),
            'transitive_constants_visited':total[2],'transitive_axioms':sorted(seen)}

def audits(project,logs,env):
    results={}
    for f in ['Inventory','AllPublicAxioms','AllPublicTypes','Statements','Definitions','Explicit','Legacy']:
        s=cmd_logged(['lean','-j2','verification/'+f+'.lean'],logs/(f+'.log'),project,env)
        if f=='Inventory':
            names={l.split('\t')[1] for l in s.splitlines() if l.startswith('EC2.') and '\t' in l}
            visible={n for n in names if not re.search(r'\.(?:_|eq_|match_\d)',n)}
        if f=='AllPublicAxioms':
            results=parse_axioms(s)
            require(set(results)==visible and visible,'inventory/axioms mismatch '+str(set(results)^visible))
            write_json(logs/'public-axioms.json',results)
        if f=='AllPublicTypes':
            checks=set(re.findall(r'^#check @([^\n]+)',(project/'verification/AllPublicTypes.lean').read_text(),re.M))
            require(checks==visible,'type inventory mismatch')
        if f=='Statements':
            selected=set((project/'verification/Declarations.txt').read_text().splitlines())
            roots=parse_axioms(s)
            require(set(roots)==selected and selected<=visible,'root inventory mismatch')
            write_json(logs/'root-axioms.json',roots)
    g=cmd_logged(['lean','-j2','verification/KernelAudit.lean'],logs/'KernelAudit.log',project,env)
    graph=inspect_graph(g,selected,visible,logs)
    for p in sorted((project/'evidence').glob('*.lean')):
        cmd_logged(['lean','-j2',str(p.relative_to(project))],logs/(p.stem+'.log'),project,env)
    return {'dependency_walk':graph,'visible_theorems':len(visible),'named_acceptance_checks':len(selected),
            'allowed_axioms':sorted(ALLOW),'observed_axioms':sorted(set().union(*(set(v) for v in results.values())))}

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--work',type=Path,default=Path('EC2-verification'))
    a.add_argument('--clean',action='store_true',help='compatibility flag: every run is clean')
    a.add_argument('--stage',type=Path,help='read-only dependency bundle with downloads/ and packages/ (optional)')
    a.add_argument('--jobs',type=int,default=3)
    a.add_argument('--download-jobs',type=int,default=8)
    args=a.parse_args()
    require(args.jobs>0 and args.download_jobs>0,'job count')
    work=args.work.resolve()
    work.mkdir(exist_ok=False,parents=True)
    logs=work/'logs';logs.mkdir();project=work/'project';project.mkdir()
    t0=time.monotonic()
    report={'start_utc':utc()}
    for f in ['EC2','EC2.lean','lean-toolchain','lakefile.toml','lake-manifest.json',
              'verification','manuscript','evidence','LICENSE','LICENSE-CONTENT.md','CITATION.cff']:
        if (ROOT/f).is_dir():
            shutil.copytree(ROOT/f,project/f,ignore=shutil.ignore_patterns('*.olean','*.ilean','*.ir','.lake','*.log','*.json'))
        else:shutil.copy2(ROOT/f,project/f)
    report['origin']=original_check(project)
    auditfiles=[p for p in (project/'verification').iterdir() if p.is_file()]+list((project/'evidence').glob('*.lean'))
    auditdigests={p.relative_to(project).as_posix():sha(p) for p in auditfiles}
    for f in ('scripts/verify.py','scripts/bootstrap.sh','scripts/check_origin.py','provenance/sources.lock',
              'provenance/artifacts.lock.json','provenance/official-cache.tsv','provenance/opening.json'):
        auditdigests[f]=sha(ROOT/f)
    write_json(logs/'audit-inputs.json',auditdigests)
    env=os.environ.copy()
    for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_EXTRA_PATH']:env.pop(k,None)
    env['LEAN_NUM_THREADS']='2';env['ELAN_TOOLCHAIN']=VERSION
    version=cmd_logged(['lean','--version'],logs/'lean-version.log',project,env)
    require('version 4.35.0' in version and COMMIT in version,'wrong compiler')
    report['compiler_commit']=COMMIT
    cmd_logged(['lake','--version'],logs/'lake-version.log',project,env)
    if args.stage:
        stage=args.stage.resolve()
        require((stage/'downloads').is_dir() and (stage/'packages').is_dir(),'bad stage')
    else:
        stage=work/'deps';(stage/'downloads').mkdir(parents=True);(stage/'packages').mkdir()
    pkg=stage/'packages';downloads=stage/'downloads';lib=work/'olean'
    paths={'EC2':project,'QuantumInfo':work/'physlib'}
    report['pins']=sources(pkg,downloads,bool(args.stage),paths,project)
    rows=cache_rows()
    if not args.stage:bootstrap(pkg,downloads,rows,env,args.download_jobs)
    report['cache_modules']=cache_check(pkg,rows)
    upstream=[pkg/n for n in sorted(set(OUTPUTS.values()))]
    env['LEAN_PATH']=os.pathsep.join(map(str,[lib]+[p/'.lake/build/lib/lean' for p in upstream]))
    env['LEAN_SRC_PATH']=os.pathsep.join(map(str,[*paths.values(),*upstream]))
    report['stage']='validated read-only' if args.stage else 'pinned network bootstrap'
    report['jobs']=args.jobs
    report['scheme']='CLI, clean project and Physlib; immutable checked third-party cache'
    report['build']=compile_clean(paths,lib,logs,env,args.jobs)
    write_json(logs/'progress.json',report)
    report['audit']=audits(project,logs,env)
    write_json(logs/'progress.json',report)
    out=cmd_logged(['leanchecker','--fresh','-v','EC2'],logs/'leanchecker-fresh.log',project,env)
    require('replaying EC2 with --fresh' in out,'missing checker replay marker')
    report['leanchecker_fresh']={'root':'EC2','exit':0}
    report['end_utc']=utc()
    report['elapsed_seconds']=round(time.monotonic()-t0,3)
    report['exit']=0
    write_json(logs/'result.json',report)
    print('Accepted mechanically. See',logs.name+'/result.json')
if __name__=='__main__':main()
