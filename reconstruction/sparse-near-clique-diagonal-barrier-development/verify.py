from pathlib import Path
import argparse,hashlib,subprocess,sys,shutil,tempfile
P=Path(__file__).resolve().parent
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def manifest(base,pin=None):
 f=base/'SHA256SUMS'
 if pin:assert H(f)==pin
 rows={}
 for line in f.read_text(encoding='utf-8').splitlines():
  h,n=line.split('  ',1);q=base/n
  assert n not in rows and q.resolve().is_relative_to(base) and H(q)==h,n
  rows[n]=h
 return rows
a=argparse.ArgumentParser();a.add_argument('--prior-reconstruction',type=Path,default=P.parent);o=a.parse_args()
rows=manifest(P)
assert set(rows)=={p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file() and p!=P/'SHA256SUMS' and '__pycache__' not in p.parts}
diag=o.prior_reconstruction/'diagonal-kelley-integrability-barrier-development'
mixed=o.prior_reconstruction/'mixed-triangle-stability-development'
sources=[
 (P/'primary','Dot-M03-SparseNearCliqueDiagonalBarrier-2026-12-26','f4cabea0267c0c7d3e8fec01fc7ed0e8401645bbcced7fd754ccc5b9f42ca210'),
 (P/'independent-review','Dot-M03-SparseNearCliqueDiagonalBarrier-IndependentReview-2026-12-26','9ae563ed3f54058e210e58b7009f5aa35aa27323a9fd73fd517f329aa3f4e299'),
 (diag/'primary','Dot-M03-DiagonalKelleyIntegrabilityBarrier-2026-12-26','ef8097b61b1415e56c9b570de916531bcb5e1c81b7a7f386f4fdc67e3239133f'),
 (diag/'independent-review','Dot-M03-DiagonalKelleyIntegrabilityBarrier-IndependentReview-2026-12-26','3a3ba585b4f8a2de66bc9dde57996f5a2b8758fe9b853d0b5d7f8eef245f8643'),
 (mixed/'primary','Dot-M03-MixedTriangleStability-2026-12-26','70c8787b5aa3932c2ab443ba2e208df2b53645401582ce574ebdbc85acd1ca96'),
 (mixed/'independent-review','Dot-M03-MixedTriangleStability-IndependentReview-2026-12-26','bf2f9f91ff4161a7afc323a2a74c9ea8b39f21a8e54f41be36b3f263ab73fac3')]
# Temporary logical source names expected by the exact original verifiers;
# copy only manifest-bound files from previously published packets.
with tempfile.TemporaryDirectory(prefix='sparse-near-clique-') as t:
 t=Path(t)
 for src,label,pin in sources:
  files=manifest(src,pin);dest=t/label;dest.mkdir()
  shutil.copyfile(src/'SHA256SUMS',dest/'SHA256SUMS')
  for n in files:
   q=dest/n;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src/n,q)
 first=t/sources[0][1];second=t/sources[1][1]
 subprocess.check_call([sys.executable,'-B',str(first/'verify.py'),'--compare',str(first/'result.json')],stdout=subprocess.DEVNULL)
 subprocess.check_call([sys.executable,'-B',str(second/'verify.py'),'--compare'])
assert (P/'primary/paper.pdf').read_bytes().startswith(b'%PDF-')
for n,h in rows.items():assert H(P/n)==h
print('PASS exact original primary and independent replays including published source pins; synthetic near-clique scale barrier only.')
