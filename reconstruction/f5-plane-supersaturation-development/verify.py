from pathlib import Path
import argparse,hashlib,subprocess,sys,json,shutil,tempfile,os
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
a=argparse.ArgumentParser();a.add_argument('--prior-packet',type=Path,default=P.parent/'mixed-triangle-stability-development');a.add_argument('--full-census',action='store_true');o=a.parse_args()
rows=manifest(P)
assert set(rows)=={p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file() and p!=P/'SHA256SUMS' and '__pycache__' not in p.parts}
sources=[
 (P/'primary','Dot-M03-F5PlaneSupersaturation-2026-12-26','0662857935a686438151da8a1463831488a4f275fbc291ce4d14cb0c5f7cb41d'),
 (P/'independent-review','Dot-M03-F5PlaneSupersaturation-IndependentReview-2026-12-26','28b0f87ba48e11f6fb98bb3038326710d58b8d5f9c531b7c419d51178bf076b1'),
 (o.prior_packet/'primary','Dot-M03-MixedTriangleStability-2026-12-26','70c8787b5aa3932c2ab443ba2e208df2b53645401582ce574ebdbc85acd1ca96'),
 (o.prior_packet/'independent-review','Dot-M03-MixedTriangleStability-IndependentReview-2026-12-26','bf2f9f91ff4161a7afc323a2a74c9ea8b39f21a8e54f41be36b3f263ab73fac3')]
# Place only the four exact manifest member sets in temp layout expected by
# original independent checker, without altering any original source bytes.
with tempfile.TemporaryDirectory(prefix='f5-plane-exact-') as t:
 t=Path(t)
 for src,label,pin in sources:
  authored=manifest(src,pin);dest=t/label;dest.mkdir()
  shutil.copyfile(src/'SHA256SUMS',dest/'SHA256SUMS')
  for n in authored:
   path=dest/n;path.parent.mkdir(parents=True,exist_ok=True)
   shutil.copyfile(src/n,path)
 independent=t/sources[1][1]
 actual=json.loads(subprocess.check_output([sys.executable,'-B',str(independent/'verify.py'),'--compare'],text=True))
 assert actual==json.loads((P/'independent-review/result.json').read_text())
 # Original independent code also replays and checks original primary checker.
 if o.full_census:
  primary=t/sources[0][1]
  rs=t/'gray-census.exe';cpp=t/'zeta-census.exe'
  subprocess.check_call(['rustc','--edition=2021','-O',str(primary/'census.rs'),'-o',str(rs)],cwd=t)
  subprocess.check_call(['g++','-O3','-std=c++20']+(['-static'] if os.name=='nt' else [])+[str(independent/'independent-zeta.cpp'),'-o',str(cpp)],cwd=t)
  def normalize(b):return b.decode('utf-8-sig').replace('\r\n','\n')
  assert normalize(subprocess.check_output([str(rs)]))==normalize((primary/'plane-census.csv').read_bytes())
  assert normalize(subprocess.check_output([str(cpp)]))==normalize((independent/'independent-census.csv').read_bytes())
  print('PASS both full 2^25 exhaustive census sources with exact CSV outputs.')
assert (P/'primary/paper.pdf').read_bytes().startswith(b'%PDF-')
for n,h in rows.items():assert H(P/n)==h
print('PASS original primary and independent Python replays; conditional exact finite-density transfer only.')
