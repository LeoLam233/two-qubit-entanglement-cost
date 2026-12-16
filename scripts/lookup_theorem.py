#!/usr/bin/env python3
"""Locate an EC2 theorem in the unmodified release and read the recorded type.
This is a convenience reader for existing evidence, not a verifier.
"""
from __future__ import annotations
import argparse,csv,json
from pathlib import Path

root=Path(__file__).resolve().parents[1]

def load(rel):
    return json.loads((root/rel).read_text(encoding='utf-8'))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('name',help='full name, or a unique dot suffix')
    p.add_argument('--explicit',action='store_true',help='origin-based fully explicit type')
    p.add_argument('--deps',action='store_true',help='also list transitive in-project constants')
    a=p.parse_args()
    with (root/'docs/DECLARATIONS.tsv').open(encoding='utf-8') as f:
        rows={r['declaration']:r for r in csv.DictReader(f,delimiter='\t')}
    if a.name in rows:n=a.name
    else:
        names=[k for k in rows if k.endswith('.'+a.name)]
        if len(names)!=1:
            p.error('No unique match. '+('Candidates:\n'+'\n'.join(names) if names else 'Use the full name.'))
        n=names[0]
    r=rows[n]
    rec=load('evidence/all-theorems/theorem-index.json')[n]
    print(n)
    print('Source:',r['source']+(':'+r['line'] if r['line'] else ''),'('+r['origin']+'; '+r['source_form']+')')
    print('Transitive axioms:',', '.join(rec['axioms']) or '(none)')
    if a.explicit or not r['type_start']:
        log='evidence/all-theorems/AllKernelTypes.log'
        start,end=rec['type_start'],rec['type_end']
    else:
        log='evidence/accepted/AllPublicTypes.log'
        start,end=int(r['type_start']),int(r['type_end'])
    print('Evidence:',log+':'+str(start)+'-'+str(end))
    with (root/log).open(encoding='utf-8') as f:
        for i,l in enumerate(f,1):
            if i>end:break
            if i>=start:print(l,end='')
    if a.deps:
        graph=load('evidence/accepted/project-edges.json')
        todo=[n];visited=set()
        while todo:
            x=todo.pop()
            if x in visited:continue
            visited.add(x)
            todo.extend(graph[x]['uses'])
        print('In-project dependency closure including root:',len(visited))
        for k in sorted(visited):print(graph[k]['kind']+'\t'+k)
if __name__=='__main__':main()
