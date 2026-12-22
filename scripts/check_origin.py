#!/usr/bin/env python3
"""Offline baseline provenance. Reconstruct the Git tree, independently of .git."""
import hashlib,json,zipfile
from pathlib import Path,PurePosixPath
ROOT=Path(__file__).resolve().parents[1]
POS=ROOT/'provenance'
COMMIT='2f426c6306c1b13554163ea113235befc4ac06db'
TREE='cd67528c76f2c4ecc2c503a908081ca8b0de3a0c'
ZIP='dade14dba88d09486d9e7cbd3b259cf47f0f30efeb64f3ae0be69c980dd4319c'
def need(b,what):
    if not b:raise RuntimeError(what)
def digest(data):return hashlib.sha256(data).hexdigest()
def git(kind,buf):return hashlib.sha1(kind+b' '+str(len(buf)).encode()+b'\0'+buf).digest()
def tree(d):
    rows=[]
    for k,v in sorted(d.items(),key=lambda kv:kv[0].encode()+(b'/' if isinstance(kv[1],dict) else b'')):
        mode,h=(b'40000',tree(v)) if isinstance(v,dict) else (b'100644',git(b'blob',v))
        rows.append(mode+b' '+k.encode()+b'\0'+h)
    return git(b'tree',b''.join(rows))
def main():
    op=json.loads((POS/'opening.json').read_text())
    need((op['commit'],op['tree'],op['zip_sha256'])==(COMMIT,TREE,ZIP),'baseline metadata')
    path=POS/('upstream-'+COMMIT+'.zip')
    need(digest(path.read_bytes())==ZIP,'upstream ZIP digest')
    root={};hashes={}
    with zipfile.ZipFile(path) as z:
        need(z.testzip() is None and z.comment==COMMIT.encode(),'CRC or comment')
        for f in z.infolist():
            if f.is_dir():continue
            top,name=f.filename.split('/',1)
            need(top=='two-qubit-entanglement-cost-'+COMMIT and name not in hashes,'path')
            data=z.read(f)
            hashes[name]=digest(data)
            parts=PurePosixPath(name).parts
            d=root
            for key in parts[:-1]:d=d.setdefault(key,{})
            d[parts[-1]]=data
    need(hashes==op['upstream_files'],'file digests')
    need(tree(root).hex()==TREE,'Git tree mismatch')
    print('upstream ZIP CRC OK, archive SHA-256:',ZIP)
    print('archive commit comment:',COMMIT)
    print('reconstructed Git tree:',TREE,'files:',len(hashes))
    current={name:h for h,name in (line.split('  ',1) for line in (ROOT/'SHA256SUMS.txt').read_text().splitlines())}
    checked=0
    for n,h in sorted(hashes.items()):
        if n.startswith('manuscript/'):
            need(digest((ROOT/n).read_bytes())==current[n],'manuscript digest: '+n)
            print(current[n],n)
        elif n.startswith(('EC2/','evidence/')) or n in (
          'lean-toolchain','lake-manifest.json','lakefile.toml','LICENSE','LICENSE-CONTENT.md','CITATION.cff'):
            need(digest((ROOT/n).read_bytes())==h,'changed: '+n)
            checked+=1
    print('byte-identical original code, pins, metadata and audits:',checked)
if __name__=='__main__':main()
