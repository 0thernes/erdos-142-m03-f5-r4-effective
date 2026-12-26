from pathlib import Path
import argparse,json,hashlib,subprocess,sys,tempfile
D=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest();ap=argparse.ArgumentParser();ap.add_argument('--compile',action='store_true');o=ap.parse_args();seen=set()
for row in (D/'SHA256SUMS').read_text().splitlines():
 h,n=row.split('  ',1);assert n not in seen and (D/n).resolve().is_relative_to(D) and H((D/n).read_bytes())==h;seen.add(n)
assert seen=={q.name for q in D.iterdir()if q.is_file()and q.name!='SHA256SUMS'}
args=[sys.executable,'-B',str(D/'primary-controls.py')]+(['--compile']if o.compile else [])
assert json.loads(subprocess.check_output(args))==json.loads((D/'primary-receipt.json').read_bytes())
assert json.loads(subprocess.check_output([sys.executable,'-B',str(D/'independent-controls.py')]))==json.loads((D/'independent-receipt.json').read_bytes())
if o.compile:
 with tempfile.TemporaryDirectory()as t:
  e=Path(t)/'gray.exe';free=Path(t)/'free.csv';subprocess.check_call(['g++','-O3','-std=c++20']+(['-static-libstdc++','-static-libgcc']if sys.platform=='win32'else[])+[str(D/'independent-gray.cpp'),'-o',str(e)]);joint=subprocess.check_output([str(e),str(free)]);assert joint.replace(b'\r\n',b'\n')==(D/'independent-joint.csv').read_bytes().replace(b'\r\n',b'\n');assert free.read_bytes().replace(b'\r\n',b'\n')==(D/'independent-free.csv').read_bytes().replace(b'\r\n',b'\n');print('PASS complete producer zeta/restricted recursion and independent Gray census')
print('PASS exact dual, witness, convex and independent controls; not a new Lean or global claim.')
