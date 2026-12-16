#!/usr/bin/env python3
"""Read back all theorem constants from EC2 by origin, not a name convention.
Run after the clean build. Uses collectAxioms plus the declaration type stored
in the imported Lean environment. No theorem or tactic is declared here.
"""
from __future__ import annotations
import argparse,json,os,re,sys
from pathlib import Path
sys.dont_write_bytecode=True
import verify as v

def parse(log,edges,public):
    records={};number=None;name=None
    for i,line in enumerate(log.splitlines(),1):
        if line.startswith('declaration\t'):
            _,module,n=line.split('\t')
            v.require(name is None and n not in records and edges[n]['module']==module,'declaration '+n)
            name=n;start=i
        if line.startswith('axioms\t'):
            _,n,raw=line.split('\t')
            v.require(name==n and i>start+1,'type boundary '+n)
            axi=sorted(raw.split(',')) if raw else []
            v.require(set(axi)<=v.ALLOW and ('sorryAx' not in raw),'axioms: '+n)
            if n in public:v.require(axi==public[n],'axiom cross-check: '+n)
            records[n]={'type_start':start+1,'type_end':i-1,'axioms':axi}
            name=None
        if line.startswith('theorem-total\t'):number=int(line.split('\t')[1])
    target={k for k,vv in edges.items() if vv['kind']=='theorem'}
    v.require(name is None and set(records)==target and number==len(records),'theorem coverage')
    v.require('⋯' not in log and '...' not in log,'truncated type output')
    return records

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--work',type=Path,required=True)
    a.add_argument('--stage',type=Path,help='default: WORK/deps')
    args=a.parse_args()
    w=args.work.resolve()
    stage=(args.stage or w/'deps').resolve()
    v.require((w/'olean/EC2.olean').is_file(),'build EC2 first')
    for m,row in json.loads((w/'logs/inputs.json').read_text()).items():
        path=m.replace('.','/')+'.lean'
        if m=='EC2' or m.startswith('EC2.'):
            v.require(row['sha256']==v.sha(v.ROOT/path)==v.sha(w/'project'/path),'changed source '+path)
    deps=[stage/'packages'/n for n in sorted(set(v.OUTPUTS.values()))]
    env=os.environ.copy()
    for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_EXTRA_PATH'):env.pop(k,None)
    env.update(LEAN_NUM_THREADS='2',ELAN_TOOLCHAIN=v.VERSION,
               LEAN_PATH=os.pathsep.join(map(str,[w/'olean']+[p/'.lake/build/lib/lean' for p in deps])),
               LEAN_SRC_PATH=os.pathsep.join(map(str,[w/'project',w/'physlib',*deps])))
    out=w/'all-theorems';out.mkdir(exist_ok=False)
    script='scripts/AllKernelTypes.lean'
    log=v.cmd_logged(['lean','-j2',script],out/'AllKernelTypes.log',v.ROOT,env)
    public=json.loads((w/'logs/public-axioms.json').read_text())
    nodes=json.loads((w/'logs/project-edges.json').read_text())
    records=parse(log,nodes,public)
    v.write_json(out/'theorem-index.json',records)
    v.write_json(out/'theorem-inputs.json',{f:v.sha(v.ROOT/f)
                 for f in [script,'scripts/read_all_theorems.py','scripts/verify.py']})
    print('All project theorem constants:',len(records),'; overlapping name-based audit:',len(public))
    print('Origin-based theorem readback accepted.')
if __name__=='__main__':main()
