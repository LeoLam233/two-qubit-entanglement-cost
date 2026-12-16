#!/usr/bin/env python3
"""Ascribe expanded physical target types to closed declarations.
Run against the compiled project, not as part of any proof. For a negative
control, make one type-changing edit per ascription in a temporary copy.
Every modified command must be rejected by Lean *for a type mismatch*.
No edits are made to the input tree, declarations, or compilation outputs.
"""
from __future__ import annotations
import argparse,hashlib,json,os,re,subprocess,sys,tempfile
from pathlib import Path
sys.dont_write_bytecode=True
import verify as v

# One local edit for each #check, in source order; type-correct expressions
# spelling out a different proposition, not syntax errors.
changes=[
    ('Real.log 2 ≤','Real.log 2 ≥'),
    ('+ (EoF σ : ℝ)','- (EoF σ : ℝ)'),
    ('(n : ℝ) *','(n + 1 : ℝ) *'),
    ('sInf (ENNReal','sSup (ENNReal'),
    ('(1,p.2))) = y / 2','(1,p.2))) = x / 2'),
    ('2 ≤ q →','3 ≤ q →'),
    ('Real.log 2 - 1 ≤','Real.log 2 - 2 ≤'),
    ('sSup {z','sInf {z'),
    ('.traceRight / Real.log 2)', '.traceRight / Real.log 3)'),
    ('Antitone d','Monotone d'),
    ('X.trace = 1','X.trace = 2'),
    ('Sᵥₙ ρ / Real.log 2','Sᵥₙ ρ / Real.log 3'),
    ('(e.distr i : ℝ) *','(e.distr i : ℝ) ^ 2 *'),
    ('2 * ‖ψ','3 * ‖ψ'),
    ('(j.1,p.1)','(i.1,p.1)'),
    ('(p.1,j.1)','(p.1,i.1)'),
    ('* σ.m (i.1.2,i.2.2)', '+ σ.m (i.1.2,i.2.2)'),
    ('= Z * Zᴴ','= (0 : Matrix r r ℂ)'),
    ('bellPairs k =','bellPairs k ≠'),
    ('Y.trace = X.trace','Y.trace = X.trace + 1'),
    ('→ Y.PosSemidef','→ ¬Y.PosSemidef'),
    ('(1 / 2 : ℝ)','(1 / 3 : ℝ)'),
    ('Real.sqrt (1 -','Real.sqrt (2 -'),
    ('atTop (𝓝 0) ↔','atTop (𝓝 1) ↔'),
    ('= ENNReal.ofReal c','= ENNReal.ofReal (c+1)'),
]

def negative(source,env,output):
    parts=re.split(r'(?m)(?=^#check \(@EC2\.)',source)
    v.require(len(parts)==len(changes)+1,'contract inventory')
    records=[]
    for idx,(before,after) in enumerate(changes,1):
        part=parts[idx]
        n=part.split()[1][2:]
        v.require(part.count(before)==1,'change is ambiguous: '+n+' '+before)
        parts[idx]=part.replace(before,after)
        records.append({'declaration':n,'before':before,'after':after,
                        'line':1+sum(p.count('\n') for p in parts[:idx])})
    changed=''.join(parts)
    with tempfile.TemporaryDirectory(prefix='ec2-contract-') as td:
        f=Path(td)/'Negative.lean'
        f.write_text(changed,encoding='utf-8')
        cmd=['lean','-j2',f.name]
        r=subprocess.run(cmd,cwd=td,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                         text=True,encoding='utf-8')
        diagnostics=[x for x in r.stdout.splitlines() if x.startswith('Negative.lean:')]
        if not (r.returncode==1 and len(diagnostics)==len(records)):
            print(r.stdout[:3000])
            print('\n'.join(diagnostics))
            raise ValueError('Unexpected control outcome')
        if any('type mismatch' not in d.lower() for d in diagnostics):
            print('\n'.join(diagnostics))
        for rec,diag in zip(records,diagnostics):
            v.require(diag.startswith('Negative.lean:'+str(rec['line'])+':') and
                      'type mismatch' in diag.lower(),'wrong diagnostic: '+diag)
            rec['observed']=diag
    v.write_json(output/'negative-controls.json',{
        'purpose':'Intentional counterchecks of the ascriptions only, not a proof input.',
        'command':cmd,'original_contracts_sha256':hashlib.sha256(source.encode()).hexdigest(),
        'mutated_contracts_sha256':hashlib.sha256(changed.encode()).hexdigest(),
        'diagnostics_sha256':hashlib.sha256(r.stdout.encode()).hexdigest(),
        'expected_lean_exit':1,'observed_lean_exit':r.returncode,
        'rejected_by_type_mismatch':len(records),'controls':records})
    print('Intentionally different statements rejected by type mismatch:',len(records))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,required=True)
    parser.add_argument('--stage',type=Path,help='default: WORK/deps')
    args=parser.parse_args()
    w=args.work.resolve()
    stage=(args.stage or w/'deps').resolve()
    lib=w/'olean'
    v.require((lib/'EC2.olean').is_file(),'build EC2 first')
    for m,info in json.loads((w/'logs/inputs.json').read_text()).items():
        p=m.replace('.','/')+'.lean'
        if m=='EC2' or m.startswith('EC2.'):
            v.require(info['sha256']==v.sha(v.ROOT/p)==v.sha(w/'project'/p),'changed input '+p)
    env=os.environ.copy()
    for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_EXTRA_PATH'):
        env.pop(k,None)
    deps=[stage/'packages'/n for n in sorted(set(v.OUTPUTS.values()))]
    env.update(LEAN_NUM_THREADS='2',ELAN_TOOLCHAIN=v.VERSION,
               LEAN_PATH=os.pathsep.join(map(str,[lib]+[p/'.lake/build/lib/lean' for p in deps])),
               LEAN_SRC_PATH=os.pathsep.join(map(str,[w/'project',w/'physlib',*deps])))
    out=w/'contracts';out.mkdir(exist_ok=False)
    filename='scripts/PhysicalContracts.lean'
    s=(v.ROOT/filename).read_text(encoding='utf-8')
    log=v.cmd_logged(['lean','-j2',filename],out/'PhysicalContracts.log',v.ROOT,env)
    names=re.findall(r'^#check \(@(EC2\.[^ ]+) :',s,re.M)
    v.require(len(names)==len(set(names))==len(changes),'contract names')
    v.require(re.findall(r'^@?(EC2\.[^ ]+) :',log,re.M)==names,'readback names')
    print('Physical ascriptions accepted:',len(names))
    negative(s,env,out)
    v.write_json(out/'contract-inputs.json',{f:v.sha(v.ROOT/f)
                 for f in [filename,'scripts/check_contracts.py','scripts/verify.py']})
    print('Contracts and negative controls passed.')
if __name__=='__main__':main()
