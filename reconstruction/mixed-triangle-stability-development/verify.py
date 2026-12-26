from pathlib import Path
import hashlib,subprocess,sys,json
P=Path(__file__).resolve().parent
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify_manifest(base,pin=None):
 f=base/'SHA256SUMS'
 if pin:assert H(f)==pin
 rows={}
 for line in f.read_text().splitlines():
  h,n=line.split('  ',1);p=base/n
  assert n not in rows and p.resolve().is_relative_to(base) and H(p)==h,n
  rows[n]=h
 return rows
rows=verify_manifest(P)
assert set(rows)=={p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file() and p!=P/'SHA256SUMS' and '__pycache__' not in p.parts}
verify_manifest(P/'primary','70c8787b5aa3932c2ab443ba2e208df2b53645401582ce574ebdbc85acd1ca96')
verify_manifest(P/'independent-review','bf2f9f91ff4161a7afc323a2a74c9ea8b39f21a8e54f41be36b3f263ab73fac3')
old=(P/'primary/paper.tex').read_text(encoding='utf-8')
assert old.count('natural four-edge density scale')==1
assert old.replace('natural four-edge density scale','natural four-point progression density scale')==(P/'paper.tex').read_text(encoding='utf-8')
assert (P/'paper.pdf').read_bytes().startswith(b'%PDF-')
old=(P/'independent-review/verify.py').read_text(encoding='utf-8')
anchor="P=Path(__file__).resolve().parent.parent/'Dot-M03-MixedTriangleStability-2026-12-26'"
assert old.count(anchor)==1
assert old.replace(anchor,"P=Path(__file__).resolve().parent/'primary'")== (P/'verify-independent-portable.py').read_text(encoding='utf-8')
assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify-independent-portable.py')],text=True))==json.loads((P/'independent-review/result.json').read_text())
for n,h in rows.items():assert H(P/n)==h
print('PASS exact primary and independent dense, row-support, Rayleigh and proper diagonal controls; no inference of premise from spread.')
