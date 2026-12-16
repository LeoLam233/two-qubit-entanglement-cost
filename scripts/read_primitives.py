#!/usr/bin/env python3
"""Print additional primitive definitions against a completed, pinned clean build."""
from __future__ import annotations
import argparse,json,os,re,sys
from pathlib import Path
sys.dont_write_bytecode=True
import verify as v
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--work',type=Path,required=True,help='completed verify.py output directory')
p.add_argument('--stage',type=Path,help='dependency stage (default: WORK/deps)')
args=p.parse_args()
work=args.work.resolve()
stage=(args.stage or work/'deps').resolve()
lib=work/'olean';pkg=stage/'packages'
v.require((lib/'EC2.olean').is_file(),'build EC2 first')
inputs=json.loads((work/'logs/inputs.json').read_text())
for n,m in inputs.items():
    if not n.startswith('EC2'):continue
    src=n.replace('.','/')+'.lean'
    v.require(m['sha256']==v.sha(v.ROOT/src)==v.sha(work/'project'/src),'changed source '+n)
upstream=[pkg/n for n in sorted(set(v.OUTPUTS.values()))]
env=os.environ.copy()
for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_EXTRA_PATH'):env.pop(k,None)
env.update(LEAN_NUM_THREADS='2',ELAN_TOOLCHAIN=v.VERSION,
           LEAN_PATH=os.pathsep.join(map(str,[lib]+[p/'.lake/build/lib/lean' for p in upstream])),
           LEAN_SRC_PATH=os.pathsep.join(map(str,[work/'project',work/'physlib',*upstream])))
out=work/'supplemental';out.mkdir(exist_ok=False)
log=out/'PrimitiveReadback.log'
v.cmd_logged(['lean','-j2','scripts/PrimitiveReadback.lean'],log,v.ROOT,env)
all_types=v.cmd_logged(['lean','-j2','scripts/AllExplicit.lean'],out/'AllExplicit.log',v.ROOT,env)
expected={l.split('@',1)[1] for l in (v.ROOT/'verification/AllPublicTypes.lean').read_text().splitlines()
          if l.startswith('#check @')}
observed={n.split('.{')[0] for n in re.findall(r'^@?(EC2\.[^ :\n]+)',all_types,re.M)}
v.require(expected==observed and '⋯' not in all_types and '...' not in all_types,'explicit type output')
v.write_json(out/'readback-inputs.json' ,{f:v.sha(v.ROOT/f) for f in
    ('scripts/PrimitiveReadback.lean','scripts/AllExplicit.lean','scripts/read_primitives.py','scripts/verify.py')})
print('Readback accepted:',log.name,'and',len(observed),'fully explicit declaration types.')
