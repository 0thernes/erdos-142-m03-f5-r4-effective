from pathlib import Path
import hashlib,json,subprocess,sys
P=Path(__file__).resolve().parent
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def manifest(base,pin=None):
 f=base/'SHA256SUMS'
 if pin:assert H(f)==pin
 rows={}
 for line in f.read_text(encoding="utf-8").splitlines():
  h,n=line.split('  ',1);p=base/n
  assert n not in rows and p.resolve().is_relative_to(base) and H(p)==h,n
  rows[n]=h
 return rows
rows=manifest(P)
assert set(rows)=={p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file() and p!=P/'SHA256SUMS' and '__pycache__' not in p.parts}
manifest(P/'primary','20f7cd28027bb124ad0bd2e3cea877f21b5c4e298bdec9a622161267ced9d69c')
manifest(P/'independent-review','0e3d1ca7767fe602f878d638266bd41154a23f3d0a5ae3813d3dbb6482eae2d3')
n=0
for name,pin in [('quadratic-primary-SHA256SUMS.txt','3d6e0e1ce7af2ea1801dd393b43fd94c4f8ed66eebaad15df7961d62ed604c5a'),('quadratic-review-SHA256SUMS.txt','8bd614f2823481a15c518f08c27301f5370c4db8b50c65a97e7aa914f519b822'),('three-space-primary-SHA256SUMS.txt','5a4cd424f788800a0d158f6895b80e1638723f9ca1d26e8f7422d90ebc8f5269'),('three-space-review-SHA256SUMS.txt','14e3716d794eb34da35c6517789d4a4f8b595c57e6cfb844db3437d6fea8346d')]:
 f=P/'dependency-metadata'/name;assert H(f)==pin;n+=len(f.read_text(encoding="utf-8").splitlines())
assert n==30
# Literal computational bodies preserved; only historical private dependency
# traversal, count field, and non-mutating output are projected.
s=(P/'primary/verify.py').read_text(encoding="utf-8")
i=s.index('A=Path(__file__)');j=s.index('rng=Random(142)',i)
s=s[:i]+s[j:]
assert s.count("'authenticated_prior_members':members,")==1
s=s.replace("'authenticated_prior_members':members,","")
assert s==(P/'verify-primary-controls.py').read_text(encoding="utf-8")
expected=json.loads((P/'primary/result.json').read_text(encoding="utf-8"));assert expected.pop('authenticated_prior_members')==n
assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify-primary-controls.py')],text=True))==expected
s=(P/'independent-review/review.py').read_text(encoding="utf-8")
old='src=B/"Dot-M03-ArrowheadQuadraticFlatRank-2026-12-26"';assert s.count(old)==1;s=s.replace(old,'src=P/"primary"')
old='assert json.loads(subprocess.check_output([sys.executable,"-B",str(src/"verify.py")]))==json.loads((src/"result.json").read_text())'
new='expected=json.loads((src/"result.json").read_text());assert expected.pop("authenticated_prior_members")==30\nassert json.loads(subprocess.check_output([sys.executable,"-B",str(P/"verify-primary-controls.py")]))==expected'
assert s.count(old)==1;s=s.replace(old,new)
old='(P/"result.json").write_text(json.dumps(result,indent=2)+"\\n");print(result)'
assert s.count(old)==1;s=s.replace(old,'print(json.dumps(result,indent=2))')
assert s==(P/'verify-independent-controls.py').read_text(encoding="utf-8")
assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify-independent-controls.py')],text=True))==json.loads((P/'independent-review/result.json').read_text(encoding="utf-8"))
assert (P/'primary/paper.pdf').read_bytes().startswith(b'%PDF-')
for name,h in rows.items():assert H(P/name)==h
print('PASS both original mathematical controls; 30 prior dependency member hashes are historical metadata, not raw source replay. Conditional terminal only.')
