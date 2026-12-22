#!/usr/bin/env python3
"""Check the repository manifest and recorded Lean results offline."""
from __future__ import annotations
import csv, hashlib, json, re, subprocess, sys, zipfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
LOGS = ROOT / 'evidence/accepted'
ALLOW = {'propext','Classical.choice','Quot.sound'}
REV = '2f426c6306c1b13554163ea113235befc4ac06db'
LEAN = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'

def need(ok, what):
    if not ok:
        raise ValueError('Release check failed: ' + what)

def text(p):
    return p.read_text(encoding='utf-8')

def data(p):
    return json.loads(text(p))

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def safe_file(name):
    rel=PurePosixPath(name)
    need(not rel.is_absolute() and rel.as_posix()==name and '..' not in rel.parts,
         'unsafe path '+name)
    p=ROOT / name
    need(p.is_file() and p.resolve().is_relative_to(ROOT) and not p.is_symlink(),name)
    return p

def manifest():
    hashes={}
    for l in text(ROOT / 'SHA256SUMS.txt').splitlines():
        h,sep,n=l.partition('  ')
        need(sep and re.fullmatch('[0-9a-f]{64}',h) and n not in hashes,n)
        need(digest(safe_file(n))==h,'digest '+n)
        hashes[n]=h
    actual={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
            if p.is_file() and p!=ROOT/'SHA256SUMS.txt' and
            not set(p.relative_to(ROOT).parts).intersection({'.lake','.git','__pycache__'})}
    need(set(hashes)==actual,'manifest coverage '+str(actual^set(hashes)))
    print('Manifest:',len(hashes),'files match; SHA256SUMS.txt excludes itself.',flush=True)
    return hashes

def audit_inputs(hashes,report):
    need(report['exit']==0 and report['origin']['commit']==REV,'revision/exit')
    need(report['compiler_commit']==LEAN and LEAN in text(LOGS/'lean-version.log'),'compiler commit')
    need(report['leanchecker_fresh']=={'root':'EC2','exit':0},'checker status')
    fresh=text(LOGS/'leanchecker-fresh.log')
    need('Command: leanchecker --fresh -v EC2' in fresh and
         'replaying EC2 with --fresh' in fresh,'fresh checker command/marker')
    need(report['origin']['archive']==data(ROOT/'provenance/opening.json')['zip_sha256'],'upstream archive')
    baseline=data(ROOT/'provenance/opening.json')['upstream_files']
    manuscript={p:h for p,h in hashes.items() if p.startswith('manuscript/')}
    need(report['origin']['manuscript']==manuscript,'manuscript hashes from the build')
    need(hashes['verification/Legacy.lean']==baseline['verification/Statements.lean'],'original readback')
    with zipfile.ZipFile(ROOT/('provenance/upstream-'+REV+'.zip')) as z:
        original_entry=z.read('two-qubit-entanglement-cost-'+REV+'/EC2.lean')
    need((ROOT/'EC2.lean').read_bytes().startswith(original_entry),'aggregator is not additive')
    need(report['pins']=={r['name']:r['rev'] for r in data(ROOT/'lake-manifest.json')['packages']},'pins')
    for n,h in data(LOGS/'audit-inputs.json').items():
        need(hashes[n]==h,'audit input '+n)
    supplemental=ROOT/'evidence/supplemental'
    for name,h in data(supplemental/'readback-inputs.json').items():
        need(hashes[name]==h,'supplemental input '+name)
    for name in ('PrimitiveReadback.log','AllExplicit.log'):
        need('\nExit code: 0\n' in text(supplemental/name),'supplemental log '+name)
    modules=data(LOGS/'inputs.json')
    built=set()
    for l in text(LOGS/'build.log').splitlines():
        if not l.startswith('OK '):continue
        m=l.split()[1]
        need(m not in built and set(modules[m]['deps'])<=built,'module order '+m)
        built.add(m)
    need('exit=0' in text(LOGS/'build.log') and built==set(modules),'complete module list')
    all_logs={p.stem for p in (LOGS/'modules').glob('*.log')}
    need(all_logs==built,'module log coverage')
    ec2={m for m in modules if m=='EC2' or m.startswith('EC2.')}
    for n in ec2:
        need(hashes[n.replace('.','/')+'.lean']==modules[n]['sha256'],'compiled source '+n)
    files={n[:-5].replace('/','.') for n in hashes if n.endswith('.lean') and
           (n.startswith('EC2/') or n=='EC2.lean')}
    need(ec2==files,'EC2 source coverage')
    closure=walk('EC2',{k:v['deps'] for k,v in modules.items()})
    need(closure=={m for m,v in modules.items() if v['root_closure']},'root module closure')
    need(built-closure=={'EC2.ConcurrenceAxiomCheck','EC2.EntropyAxiomCheck'},'standalone audits')
    counts={'ec2':len(ec2),'ec2_root_closure':len(closure & ec2),
            'physlib':len(built-ec2),'built':len(built)}
    need(counts==report['build'] and counts==dict(ec2=129,ec2_root_closure=127,physlib=52,built=181),
         'module totals')
    for f in (LOGS/'modules').glob('*.log'):
        need(text(f).strip().endswith('Exit code: 0'),'module '+f.name)
    checker_logs={p.stem for p in (ROOT/'verification').glob('*.lean')}
    checker_logs|={p.stem for p in (ROOT/'evidence').glob('*.lean')}
    for n in checker_logs|{'lean-version','lake-version','leanchecker-fresh'}:
        need('\nExit code: 0\n' in text(LOGS/(n+'.log')),'exit status '+n)
    cache={l.split('\t')[1] for l in text(ROOT/'provenance/official-cache.tsv').splitlines()}
    payloads=data(ROOT/'provenance/artifacts.lock.json')
    need(set(payloads)==cache and len(cache)==report['cache_modules']==3777,'cache rows')
    need(all(set(x)=={'.olean','.olean.private','.olean.server','.ir'} for x in payloads.values()),
        'official cache payload list')
    bootstrap=text(LOGS/'bootstrap.log')
    need('Verified 3777 official cached modules (4 payload hashes per module)' in bootstrap and
         '+ leanchecker --fresh -v EC2' in bootstrap and
         bootstrap.strip().endswith('Accepted mechanically. See logs/result.json'),'bootstrap log')
    print('Build inputs and logs:',counts)
    print('Compiler warning markers:',sum(text(p).count('warning:') for p in (LOGS/'modules').glob('*.log')))
    print('Fresh checker: EC2, command and exit 0 recorded.')

def walk(root,graph):
    todo=[root];seen=set()
    while todo:
        n=todo.pop()
        if n in seen:continue
        seen.add(n)
        todo.extend(graph[n])
    return seen

def read_axioms(path):
    log=text(path)
    res={}
    for m in re.finditer(r"^'(.+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M):
        n=m[1]
        ax=sorted(s.strip() for s in (m[2] or '').split(',') if s.strip())
        need(n not in res and set(ax)<=ALLOW,'axioms '+n)
        res[n]=ax
    need('sorryAx' not in log,'sorryAx in '+path.name)
    return res

def checks(stem):
    return {l.split('@',1)[1] for l in text(ROOT/('verification/'+stem+'.lean')).splitlines()
            if l.startswith('#check @')}

def audit_statements(report):
    names={l.split('\t')[1] for l in text(LOGS/'Inventory.log').splitlines()
           if l.startswith('EC2.') and '\t' in l}
    visible={n for n in names if not re.search(r'\.(?:_|eq_|match_\d)',n)}
    selected=set(text(ROOT/'verification/Declarations.txt').splitlines())
    need(checks('Statements')==checks('Explicit')==selected and
         checks('AllPublicTypes')==visible,'named #check coverage')
    ax=read_axioms(LOGS/'AllPublicAxioms.log')
    sub=read_axioms(LOGS/'Statements.log')
    need(ax==data(LOGS/'public-axioms.json') and set(ax)==visible,'public axiom reports')
    need(sub==data(LOGS/'root-axioms.json')=={n:ax[n] for n in selected},'selected axiom reports')
    need(len(visible)==report['audit']['visible_theorems']==928,'visible theorem total')
    need(len(selected)==report['audit']['named_acceptance_checks']==132,'selected theorem total')
    for label,scope in [('Statements',selected),('Explicit',selected),('AllPublicTypes',visible)]:
        actual=text(LOGS/(label+'.log'))
        for n in scope:need(re.search('^@?'+re.escape(n)+r'(?:\.\{|\s|:)',actual,re.M),'type '+n)
    complete=text(ROOT/'evidence/supplemental/AllExplicit.log')
    seen={n.split('.{')[0] for n in re.findall(r'^@?(EC2\.[^ :\n]+)',complete,re.M)}
    need(seen==visible and '⋯' not in complete and '...' not in complete,'explicit statement coverage')
    raw=text(LOGS/'Statements.log')
    for n in ['strong_superadditivity','arbitrary_partner_additivity','formation_tensor_power',
              'entanglement_cost_formula','balanced_block_entropy','fixed_axis_concurrence']:
        entry='EC2.Closed.'+n
        need(entry in selected,'missing target '+entry)
        start=re.search('^@?'+re.escape(entry)+r'\s*:',raw,re.M)
        need(start is not None,'missing type '+entry)
        stop=raw.index("\n'"+entry+"'",start.start())
        signature=raw[start.start():stop]
        for interface in ('RectangularHanner','WoottersFormation','WoottersSpectralFormula',
                          'HHTRegularization','TensorPowerStrong','FixedAxisConcurrence'):
            need(interface not in signature,'literature parameter in '+entry)
    document=text(ROOT/'docs/ROOT_READBACK.md')
    fence=chr(96)*3
    snippets=re.findall(fence+r'text\n(.*?)\n'+fence,document,re.S)
    definitions=text(LOGS/'Definitions.log')
    need(len(snippets)==32 and all(s in raw or s in definitions for s in snippets),'root documentation excerpts')
    print('Typed declarations:',len(visible),'name-filtered items,',len(selected),'selected for expanded readback.')
    print('Axioms:',sorted(set().union(*map(set,ax.values()))))
    return visible,selected

def audit_contracts(hashes,visible):
    folder=ROOT/'evidence/contracts'
    for n,h in data(folder/'contract-inputs.json').items():
        need(hashes[n]==h,'contract input '+n)
    p=ROOT/'scripts/PhysicalContracts.lean'
    raw=text(p)
    report=data(folder/'negative-controls.json')
    need(report['original_contracts_sha256']==digest(p),'ascription digest')
    log=text(folder/'PhysicalContracts.log')
    need('\nExit code: 0\n' in log,'ascription log')
    declarations=re.findall(r'^#check \(@(EC2\.[^ ]+) :',raw,re.M)
    need(declarations==re.findall(r'^@?(EC2\.[^ ]+) :',log,re.M),'ascription target names')
    need(len(declarations)==len(set(declarations))==25 and set(declarations)<=visible,'contract coverage')
    need(report['observed_lean_exit']==report['expected_lean_exit']==1,'intentional control status')
    rows=report['controls']
    need([r['declaration'] for r in rows]==declarations,'contract counterpart names')
    need(len(rows)==report['rejected_by_type_mismatch'],'countercheck totals')
    parts=re.split(r'(?m)(?=^#check \(@EC2\.)',raw)
    for j,r in enumerate(rows,1):
        need(parts[j].count(r['before'])==1 and r['before']!=r['after'],'ambiguous edit')
        parts[j]=parts[j].replace(r['before'],r['after'])
        need(r['line']==1+sum(x.count('\n') for x in parts[:j]),'contract line')
        need(r['observed'].startswith('Negative.lean:'+str(r['line'])+':') and
             'type mismatch' in r['observed'].lower(),'control mismatch')
    need(report['mutated_contracts_sha256']==hashlib.sha256(''.join(parts).encode()).hexdigest(),
         'countercheck digest')
    print('Expanded target ascriptions:',len(declarations),'accepted;',
          len(rows),'different types rejected (negative controls).')

def audit_paper(rows):
    source=text(ROOT/'manuscript/EC2_PROOF.tex').splitlines()
    links=text(ROOT/'docs/CLAIM_MAP.md')
    equations={int(n):i for i,line in enumerate(source,1)
               for n in re.findall(r'\\label\{eq:(\d+)\}',line)}
    ranges=re.findall(r'\[\((\d+)\)[^\]]*\]\(\.\./manuscript/EC2_PROOF\.tex#L(\d+)-L(\d+)\)',links)
    need(sorted(int(n) for n,_,_ in ranges)==sorted(equations)==list(range(1,26)),'numbered equations')
    for n,a,b in ranges:
        need(1<=int(a)<=equations[int(n)]<=int(b)<=len(source),'TeX reference '+n)
    index={r['declaration']:(r['source'],r['line']) for r in rows if r['paper_map']=='yes'}
    refs=re.findall(r'\[`(EC2\.[^`]+)`\]\(\.\./([^#)]+)#L(\d+)\)',links)
    need(set(index)=={n for n,_,_ in refs},'Lean references')
    for n,path,line in refs:
        need(index[n]==(path,line),'Lean source location '+n)
    print('Paper references:',len(equations),'equations and',len(index),'declarations.')

def audit_edges(report,visible,selected,hashes):
    nodes={};seen=set();summary=None
    for l in text(LOGS/'KernelAudit.log').splitlines():
        f=l.split('\t')
        if f[0]=='constant':
            _,mod,kind,n,status,uses=f
            need(kind not in ('opaque','axiom') and n not in nodes,'forbidden or duplicate '+n)
            nodes[n]={'module':mod,'kind':kind,'status':status,'uses':sorted(uses.split(',')) if uses else []}
        elif f[0]=='dependency-axiom':seen.add(f[1])
        elif f[0]=='total':summary=list(map(int,f[1:]))
    need(nodes==data(LOGS/'project-edges.json'),'direct edge log')
    compiler={n for n,v in nodes.items() if v['status']=='compiler'}
    safe={n for n,v in nodes.items() if v['status']=='safe'}
    d=report['audit']['dependency_walk']
    need(safe|compiler==set(nodes) and len(compiler)==5 and sorted(compiler)==d['compiler_only'],
         'compiler helper inventory')
    need(all(n.endswith('._unsafe_rec') and nodes[n]['module']=='EC2.ConsequencesTensorDefs'
         for n in compiler),'compiler helper names')
    need(visible<=safe and all(set(nodes[n]['uses'])<=safe for n in safe),
         'a compiler-only or unresolved dependency is reachable')
    need(seen==set(d['transitive_axioms'])==ALLOW,'dependency axioms')
    need(summary==[len(nodes),sum(v['kind']=='theorem' for v in nodes.values()),
                   d['transitive_constants_visited']],'graph summary')
    edges={k:v['uses'] for k,v in nodes.items()}
    recorded=data(LOGS/'selected-project-closure.json')
    need(set(recorded)==selected,'closure keys')
    for n in selected:
        need(sorted(walk(n,edges))==recorded[n],'closure '+n)
    ec=set(recorded['EC2.Closed.entanglement_cost_formula'])
    need({'EC2.wootters_spectral','EC2.wootters_formation','EC2.complex_rectangular_hanner',
          'EC2.Operational.uniform_converse','EC2.Operational.achievable_above'}<=ec,
         'operational proof path')
    print('All-project walk:',len(safe),'safe starts;',len(compiler),'unreachable compiler auxiliaries;',
          summary[-1],'visited constants (including dependencies).')
    directory=ROOT/'evidence/all-theorems'
    for name,h in data(directory/'theorem-inputs.json').items():need(hashes[name]==h,'theorem input '+name)
    raw=text(directory/'AllKernelTypes.log')
    need('\nExit code: 0\n' in raw and '⋯' not in raw and '...' not in raw,'full theorem log')
    info={};n=None;count=None
    for i,l in enumerate(raw.splitlines(),1):
        fs=l.split('\t')
        if fs[0]=='declaration':
            need(n is None,'nested theorem type')
            _,mod,n=fs;first=i+1
            need(n not in info and nodes[n]['module']==mod,'origin '+n)
        if fs[0]=='axioms':
            need(n and fs[1]==n and first<i,'empty or unmatched type')
            axioms=sorted(fs[2].split(',')) if fs[2] else []
            need(set(axioms)<=ALLOW,'theorem constant axioms '+n)
            info[n]={'type_start':first,'type_end':i-1,'axioms':axioms}
            n=None
        if fs[0]=='theorem-total':count=int(fs[1])
    need(info==data(directory/'theorem-index.json') and count==len(info)==1392,'kernel types index')
    need(set(info)=={k for k,v in nodes.items() if v['kind']=='theorem'},'all theorem constants')
    for k,ax in data(LOGS/'public-axioms.json').items():
        need(ax==info[k]['axioms'],'name/origin axiom cross-check '+k)
    with (ROOT/'docs/DECLARATIONS.tsv').open(encoding='utf-8') as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    need(len(rows)==len(info) and set(info)=={r['declaration'] for r in rows},'all theorem index')
    audit_paper(rows)
    src={};exposed=set();private=set()
    original=data(ROOT/'provenance/opening.json')['upstream_files']
    target=set(re.findall(r'\[\x60(EC2\.[^\x60]+)\x60\]\(',text(ROOT/'docs/CLAIM_MAP.md')))
    spans={
        'type':text(LOGS/'AllPublicTypes.log').splitlines(),
        'explicit':text(ROOT/'evidence/supplemental/AllExplicit.log').splitlines(),
        'axioms':text(LOGS/'AllPublicAxioms.log').splitlines()}
    for r in rows:
        n=r['declaration'];p=safe_file(r['source'])
        need(nodes[n]['module']==r['module'] and r['source']==r['module'].replace('.','/')+'.lean',
             'index '+n)
        need(r['origin']==('upstream' if r['source'] in original else 'added'),'source origin '+n)
        need([int(r['kernel_start']),int(r['kernel_end'])]==
             [info[n]['type_start'],info[n]['type_end']],'type span '+n)
        need((n in selected)==(r['selected_readback']=='yes') and
             (n in target)==(r['paper_map']=='yes'),'selection '+n)
        for kind,lines in spans.items():
            a,b=r[kind+'_start'],r[kind+'_end']
            if n not in visible:
                need(not a and not b,'unexpected span '+n)
            else:
                i,j=int(a),int(b)
                need(1<=i<=j<=len(lines) and n in lines[i-1],'named span '+n)
        if r['line']:
            if p not in src:src[p]=text(p).splitlines()
            line=src[p][int(r['line'])-1]
            name=re.search(r'\b(?:theorem|lemma)\s+(\S+)',line)
            need(name and n.endswith('.'+name[1]),'source line '+n)
            if line.startswith('private '):
                need(r['source_form']=='private','private declaration '+n)
                private.add(n)
            else:
                need(r['source_form']=='public','public declaration '+n)
                exposed.add(n)
        else:need(r['source_form']=='other','source form '+n)
    need(len(private)==15 and len(exposed)==890 and selected|target<=exposed,'source index totals')
    need(exposed-visible=={'EC2.Entropy.eq_zero_of_nonneg_mass_zero'},'name-filter difference')
    need(sum(r['source_form']!='other' and r['origin']=='added' for r in rows)==460,'added source count')
    need(sum(r['source_form']!='other' and r['origin']=='upstream' for r in rows)==445,'old source count')
    print('Origin-based types and axioms:',len(info),'theorem constants;',
          len(exposed),'public and',len(private),'private source theorems/lemmas.')
    print('Paper map:',len(target),'distinct declarations;',len(selected|target),
          'in union with expanded readback list.')

def main():
    hashes=manifest()
    subprocess.run([sys.executable,'-B',str(ROOT/'scripts/check_origin.py')],check=True)
    report=data(LOGS/'result.json')
    audit_inputs(hashes,report)
    visible,selected=audit_statements(report)
    audit_edges(report,visible,selected,hashes)
    audit_contracts(hashes,visible)
    print('Offline evidence consistency OK. Rebuild and replay with bash scripts/bootstrap.sh.')

if __name__=='__main__':main()
