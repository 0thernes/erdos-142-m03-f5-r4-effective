from pathlib import Path
import argparse,hashlib,subprocess,sys,json
P=Path(__file__).resolve().parent
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def manifest(base,pin=None):
 f=base/'SHA256SUMS'
 if pin:assert H(f)==pin
 rows={}
 for line in f.read_text().splitlines():
  h,n=line.split('  ',1);p=base/n
  assert n not in rows and p.resolve().is_relative_to(base) and H(p)==h,n
  rows[n]=h
 return rows
a=argparse.ArgumentParser();a.add_argument('--plane-packet',type=Path,default=P.parent/'f5-plane-supersaturation-development');o=a.parse_args()
rows=manifest(P)
assert set(rows)=={p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file() and p!=P/'SHA256SUMS' and '__pycache__' not in p.parts}
n=0
n+=len(manifest(P/'primary','3d6e0e1ce7af2ea1801dd393b43fd94c4f8ed66eebaad15df7961d62ed604c5a'))
manifest(P/'independent-review','8bd614f2823481a15c518f08c27301f5370c4db8b50c65a97e7aa914f519b822')
n+=len(manifest(o.plane_packet/'primary','0662857935a686438151da8a1463831488a4f275fbc291ce4d14cb0c5f7cb41d'))
n+=len(manifest(o.plane_packet/'independent-review','28b0f87ba48e11f6fb98bb3038326710d58b8d5f9c531b7c419d51178bf076b1'))
assert n==19
# M04 protected sources are not included. Bind original metadata manifests
# exactly, and do not claim their individual members were replayed here.
m=0
for name,pin in [('m04-primary-SHA256SUMS.txt','b1fb77a4caa91ba85c948e13cdba3b1c7ee022477b000552a6ac7f1d959fd454'),('m04-independent-SHA256SUMS.txt','17635dc9e637494cccc87cd7b59165b56a615959201ea215d9942b9b738976ef')]:
 f=P/'dependency-metadata'/name;assert H(f)==pin;m+=len(f.read_text().splitlines())
assert m==8
# Verify precise projection of original review: replace dependency traversal and
# remove historical authenticated-member count only. Mathematical controls unchanged.
s=(P/'independent-review/verify.py').read_text()
i=s.index('A=Path(__file__)');j=s.index('assert json.loads(subprocess',i)
s=s[:i]+"P=Path(__file__).resolve().parent/'primary'\n"+s[j:]
assert s.count("'authenticated_source_members':members,")==1
s=s.replace("'authenticated_source_members':members,","")
assert s==(P/'verify-independent-controls.py').read_text()
expected=json.loads((P/'independent-review/result.json').read_text())
assert expected.pop('authenticated_source_members')==n+m
actual=json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify-independent-controls.py')],text=True))
assert actual==expected
assert (P/'primary/paper.pdf').read_bytes().startswith(b'%PDF-')
for name,h in rows.items():assert H(P/name)==h
print('PASS original primary and independent mathematical controls; 19 actual source members authenticated, 8 M04 prior metadata-only members. Restricted high-rank terminal only.')
