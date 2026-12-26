from pathlib import Path
from itertools import product
from fractions import Fraction as F
import hashlib,json,subprocess,sys,random
P=Path(__file__).resolve().parent.parent/'Dot-M03-MixedTriangleStability-2026-12-26'
assert hashlib.sha256((P/'SHA256SUMS').read_bytes()).hexdigest()=='70c8787b5aa3932c2ab443ba2e208df2b53645401582ce574ebdbc85acd1ca96'
for line in (P/'SHA256SUMS').read_text().splitlines():
 h,n=line.split('  ',1);assert hashlib.sha256((P/n).read_bytes()).hexdigest()==h
out=subprocess.check_output([sys.executable,'-B',str(P/'verify.py')],text=True)
assert json.loads(out)==json.loads((P/'result.json').read_text())
# Alternative finite census: explicit dense adjacency, ordered triangle sum.
# The theorem's stronger row-support existence is checked in its nonempty regime.
counts=[];near=0;rows_found=0;all_transfer=0
for n in range(1,6):
 pairs=[(i,j) for i in range(n) for j in range(i,n)]
 sat=0;total=0;near_n=0;nonclique_near=0
 for mask in range(1<<len(pairs)):
  A=[[0]*n for _ in range(n)]
  for k,(i,j) in enumerate(pairs):
   A[i][j]=A[j][i]=(mask>>k)&1
  E=sum(map(sum,A))
  T=sum(A[i][j]*A[j][k]*A[k][i] for i,j,k in product(range(n),repeat=3))
  assert T*T<=E**3
  if E and T*T==E**3:
   S={i for i in range(n) if any(A[i])}
   assert all(A[i][j]==int(i in S and j in S) for i,j in product(range(n),repeat=2))
   sat+=1
  if E and 28**2*T*T>27**2*E**3:
   near+=1;near_n+=1
   works=0
   for row in A:
    if not any(row):continue
    edit=sum(abs(A[i][j]-row[i]*row[j]) for i,j in product(range(n),repeat=2))
    lhs=28*E-edit
    if lhs>=0 and lhs*lhs*E>=(28*T)**2:
     works+=1
   assert works
   rows_found+=works
   if T*T<E**3:nonclique_near+=1
  if n==5:
   # Verify affine-pair bijections independent of binary adjacency.
   # Every row support is a possible repair (not just best arbitrary subset).
   dk=sum(A[x][(x+h)%5]*A[(x+2*h)%5][(x+3*h)%5] for x in range(5) for h in range(1,5))
   for row in A:
    edit=sum(abs(A[i][j]-row[i]*row[j]) for i,j in product(range(5),repeat=2))
    da=sum(row[x]*row[(x+h)%5]*row[(x+2*h)%5]*row[(x+3*h)%5] for x in range(5) for h in range(1,5))
    assert abs(da-dk)<=2*edit
    all_transfer+=1
  total+=1
 counts.append(dict(n=n,all_kernels=total,positive_saturation=sat,near_regime=near_n,nonclique_near=nonclique_near))
# Larger near-clique perturbations test row-support guarantee with exact arithmetic.
rng=random.Random(142);large=0;largenonzero=0
for n in [12,18,24,32]:
 for _ in range(32):
  k=rng.randrange(n//2,n+1)
  A=[[int(i<k and j<k) for j in range(n)] for i in range(n)]
  for _ in range(rng.randrange(1,4)):
   i=rng.randrange(n);j=rng.randrange(n);A[i][j]^=1;A[j][i]=A[i][j]
  E=sum(map(sum,A));T=sum(A[i][j]*A[j][k]*A[k][i] for i,j,k in product(range(n),repeat=3))
  if E and 28**2*T*T>27**2*E**3:
   large+=1;largenonzero+=T*T<E**3
   assert any((lambda edit:28*E>=edit and (28*E-edit)**2*E>=(28*T)**2)(sum(abs(A[i][j]-row[i]*row[j]) for i,j in product(range(n),repeat=2))) for row in A if any(row))
# Exact rational Rayleigh bound, even stronger simple algebraic constant 5/2.
quadratic=0
for x,y in product([F(i,7) for i in range(25)],repeat=2):
 assert F(5,2)*(x*x+y*y)-2*x*(x+y)==((x-2*y)**2+y*y)/2>=0
 quadratic+=1
# Bipartite wedge ratio squared = (a+b)^2/(8ab), near one for convergents of 3+2sqrt2.
bipartite=[]
for a,b in [(6,1),(29,5),(169,29),(985,169)]:
 ratio2=F((a+b)**2,8*a*b)
 bipartite.append(str(ratio2))
assert abs(F(bipartite[-1])-1)<F(1,100000)
print(json.dumps({'original_replay':'PASS','independent_dense_census':counts,'near_regime_row_support_kernels':near,'qualifying_nonempty_rows':rows_found,'all_row_support_diagonal_controls':all_transfer,'larger_near_clique_controls':large,'larger_nonexact_near_controls':largenonzero,'rational_rayleigh_controls':quadratic,'bipartite_wedge_ratio_squared':bipartite,'scope':'finite controls supporting independent analytic stability review; no derivation of premise from spread'},indent=2))
