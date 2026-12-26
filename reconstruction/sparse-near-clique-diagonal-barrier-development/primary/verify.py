from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from random import Random
import math,json,argparse,hashlib
A=Path(__file__).resolve().parent.parent
pins=[('Dot-M03-DiagonalKelleyIntegrabilityBarrier-2026-12-26','ef8097b61b1415e56c9b570de916531bcb5e1c81b7a7f386f4fdc67e3239133f'),('Dot-M03-DiagonalKelleyIntegrabilityBarrier-IndependentReview-2026-12-26','3a3ba585b4f8a2de66bc9dde57996f5a2b8758fe9b853d0b5d7f8eef245f8643'),('Dot-M03-MixedTriangleStability-2026-12-26','70c8787b5aa3932c2ab443ba2e208df2b53645401582ce574ebdbc85acd1ca96'),('Dot-M03-MixedTriangleStability-IndependentReview-2026-12-26','bf2f9f91ff4161a7afc323a2a74c9ea8b39f21a8e54f41be36b3f263ab73fac3')]
members=0
for name,seal in pins:
 p=A/name;assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()==seal
 for line in (p/'SHA256SUMS').read_text().splitlines():
  h,n=line.split('  ',1);assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h;members+=1
# Exact line Bernoulli expectation and deletion/AP ratio.
linecontrols=0
for a in [F(1,5),F(1,10),F(1,50),F(1,125)]:
 beta=a*a*(1-3*a*a+2*a**3);bc=F(0);delc=F(0);ac=F(0)
 for mask in range(32):
  z=mask.bit_count();pr=a**z*(1-a)**(5-z)
  if mask&3==3 and z<=3:bc+=pr
  if mask&1 and z>=4:delc+=pr*(z-1)
  if z>=4:
   assert (z*(z-1))<=3*4*math.comb(z,4) and 4*math.comb(z,4)<=z*(z-1)
   ac+=pr*z*(z-1)
  linecontrols+=1
 assert bc==beta and delc/a==12*a**3-8*a**4 and ac==20*(3*a**4-2*a**5)
# Rational sufficient dimension and constants.
def dimension(a,zeta,r,R):
 beta=a*a*(1-3*a*a+2*a**3);eps=min(a*a/100,zeta*zeta/8,F(1,100));n=max(1,12*r)
 while True:
  N=5**n;C=1+n+n*(n+1)//2;B=r*(n+C+3)
  if N>=max(100/a**3,5*(4/(beta*zeta*zeta))**R) and 2*eps**2*beta**2*5**(n-12*r)/5>=4+3*n+2*(r+1)+3*B and N*eps**2*beta**4/10>=4+6*n and N*a**6/2>=3+3*n:
   return n,eps,beta
  n+=1
examples=[];budget=0
for a,zeta,r,R in product([F(1,5),F(1,25),F(1,125)],[F(1,4),F(1,10)],[0,2,5],[1,4,8]):
 n,eps,beta=dimension(a,zeta,r,R);N=5**n
 assert (1+eps)/(1-eps)<=1+3*eps and (3*eps+eps*eps)/(1-eps)**2<=4*eps
 for s in range(1,R+1):assert (4*eps)**s+F(5,N)*(2/beta)**s<=zeta**(2*s)
 emin=a*a-beta-3*eps*a*a-(1+eps)*a/N
 emax=a*a-beta+(4*eps+F(1,N))*a*a
 assert emin>=F(5,2)*a**4 and emax<=4*a**4
 assert (1-F(1,N))*(1-eps)*beta>=F(4,5)*a*a
 assert (1+eps)**2<=F(21,20) and 4*a**3<(1-eps)*a/4
 assert F(3,4)*F(5,2)/F(21,20)>F(21,20)
 assert 12/(1-eps)**2<13 and 13<=17*F(4,5)
 assert F(5,2)>=2*F(21,20)**2 and 4<=7*F(4,5)**2
 examples.append([str(a),str(zeta),r,R,n]);budget+=1
# Exact abstract clique-removal model. Direct all-clique distances and
# triangle union bounds using small matchings (deletion degree<b/4).
nearest=0
for n in range(5,10):
 for k in range(1,n//2+1):
  M=(1<<n)-1;rows=[M]*n
  for i in range(k):
   rows[2*i]^=1<<(2*i+1);rows[2*i+1]^=1<<(2*i)
  e=sum(n-row.bit_count() for row in rows)
  distances=[]
  for s in range(1<<n):
   edit=sum((row^(s if s>>i&1 else 0)).bit_count()for i,row in enumerate(rows))
   distances.append(edit)
  assert min(distances)==e and distances.count(e)==1 and distances[-1]==e
  nearest+=len(distances)
# Actual affine F5^3 deletion constructions, exact ordered D, triangle overlap
# and find a finite illustration of both scale inequalities (not spread claim).
V=list(product(range(5),repeat=3));N=len(V);index={x:i for i,x in enumerate(V)}
dirs=[h for h in V if any(h) and next(v for v in h if v)==1]
lines=set()
for h in dirs:
 for x in V:
  lines.add(sum(1<<index[tuple((a+j*b)%5 for a,b in zip(x,h))]for j in range(5)))
assert len(lines)==775
rng=Random(5142);examples_actual=[];phys=0
for k in [17,20,24,30]:
 for _ in range(20):
  pts=sorted(rng.sample(range(N),k));mask=sum(1<<x for x in pts)
  rows=[mask if mask>>x&1 else 0 for x in range(N)]
  ap=0
  for line in lines:
   inside=line&mask;c=inside.bit_count()
   if c>=4:
    ap+=4*math.comb(c,4)
    for x in pts:
     if inside>>x&1:rows[x]&=~(inside^(1<<x))
  E=k*k-sum(row.bit_count()for row in rows);p=F(k*k-E,N*N);e=F(E,N*N);b=F(k,N)
  dmax=F(max(k-rows[x].bit_count()for x in pts),N)
  T=sum((rows[x]&rows[y]).bit_count()for x in pts for y in pts if rows[x]>>y&1)
  t=F(T,N**3)
  assert 3*b*e-3*dmax*e<=b**3-t<=3*b*e
  assert e/3<=F(ap,N*N)<=e
  assert all(rows[x]>>y&1==rows[y]>>x&1 for x,y in product(pts,repeat=2))
  DD=0
  for x,h in product(V,V):
   if not any(h):continue
   xx=[index[tuple((a+j*c)%5 for a,c in zip(x,h))]for j in range(4)]
   DD+=((rows[xx[0]]>>xx[1])&1)*((rows[xx[2]]>>xx[3])&1)
  assert DD==0;phys+=1
  if E and dmax<b/4 and 2*p*p<=e<=7*p*p and (1-p)**2*p**3>=t*t and (17*p>=1 or t*t>=(1-17*p)**2*p**3):
   if not examples_actual:examples_actual.append(dict(points=pts,p=str(p),edit=str(e),triangle=str(t),proper_AP=str(F(ap,N*N)),max_deleted_degree=str(dmax),scope='finite geometry illustration only; simultaneous spread/moment theorem is probabilistic'))
result={'prior_authenticated_members':members,'line_bernoulli_controls':linecontrols,'dimension_budgets':budget,'dimension_examples':examples[:3]+examples[-3:],'abstract_nearest_clique_controls':nearest,'actual_affine_kernel_controls':phys,'finite_actual_example':examples_actual,'scope':'synthetic near-integrable kernels, not actual AP-free sets; exact sparsity/repair-scale obstruction only'}
a=argparse.ArgumentParser();a.add_argument('--compare');o=a.parse_args()
if o.compare:assert result==json.loads(Path(o.compare).read_text())
print(json.dumps(result,indent=2))
