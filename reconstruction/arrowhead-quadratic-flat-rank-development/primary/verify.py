from fractions import Fraction as F
from itertools import product
from random import Random
from pathlib import Path
import hashlib,json,argparse
A=Path(__file__).resolve().parent.parent
pins=[('Dot-M03-QuadraticPlaneTerminal-2026-12-26','3d6e0e1ce7af2ea1801dd393b43fd94c4f8ed66eebaad15df7961d62ed604c5a'),('Dot-M03-QuadraticPlaneTerminal-IndependentReview-2026-12-26','8bd614f2823481a15c518f08c27301f5370c4db8b50c65a97e7aa914f519b822'),('Dot-M03-F5ThreeSpaceIncidence-2026-12-26','5a4cd424f788800a0d158f6895b80e1638723f9ca1d26e8f7422d90ebc8f5269'),('Dot-M03-F5ThreeSpaceIncidence-IndependentReview-2026-12-26','14e3716d794eb34da35c6517789d4a4f8b595c57e6cfb844db3437d6fea8346d')]
members=0
for folder,seal in pins:
 p=A/folder;assert hashlib.sha256((p/'SHA256SUMS').read_bytes()).hexdigest()==seal
 for line in (p/'SHA256SUMS').read_text().splitlines():
  h,n=line.split('  ',1);assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h;members+=1
rng=Random(142)
def rank(M):
 M=[list(row) for row in M];r=0
 for j in range(len(M[0])):
  i=next((i for i in range(r,len(M)) if M[i][j]%5),None)
  if i is None:continue
  M[i],M[r]=M[r],M[i];z=pow(M[r][j]%5,-1,5);M[r]=[z*x%5 for x in M[r]]
  for i in range(r+1,len(M)):
   z=M[i][j]%5;M[i]=[(x-z*y)%5 for x,y in zip(M[i],M[r])]
  r+=1
 return r
# Shared-support symmetric pencil over F5: P2 characteristic irreducible,
# every nonzero combination with I is nonsingular. Replicate for rank 2t.
def pencil(t):
 P1=[[int(i==j) for j in range(2*t)] for i in range(2*t)]
 block=[[0,1],[1,2]]
 P2=[[block[i%2][j%2] if i//2==j//2 else 0 for j in range(2*t)] for i in range(2*t)]
 for a,b in product(range(5),repeat=2):
  if a or b:assert rank([[a*x+b*y for x,y in zip(row1,row2)] for row1,row2 in zip(P1,P2)])==2*t
 return [P1,P2]
def polar(Ps,q,ell,constant,legs):
 n=len(Ps[0]);K=1+ell*q;M=[[0]*(n*K) for _ in range(n*K)]
 def put(i,j,c):
  B=[[sum(z*P[x][y] for z,P in zip(c,Ps))%5 for y in range(n)] for x in range(n)]
  for x,y in product(range(n),repeat=2):
   M[i*n+x][j*n+y]=B[x][y]
   if i!=j:M[j*n+y][i*n+x]=B[x][y]
 put(0,0,constant)
 for j,(mixed,pure) in enumerate(legs):
  for a,c in enumerate(mixed):put(0,1+j*q+a,c)
  for (a,b),c in zip([(a,b)for a in range(q)for b in range(a,q)],pure):put(1+j*q+a,1+j*q+b,c)
 return M
def category(constant,legs):
 active=[(any(any(v)for v in mix),any(any(v)for v in pure))for mix,pure in legs]
 indices=[j for j,(x,y) in enumerate(active) if x or y]
 if not any(constant) and not indices:return 0
 return 1 if not indices or (len(indices)==1 and active[indices[0]][1]) else 2
checks=0;rank2=0;exact_count=0
for t,q,ell in product([1,2],[1,2,3],[0,1,2]):
 Ps=pencil(t);R=2*t;z=(0,0);v=q*(q+1)//2
 for _ in range(35):
  const=tuple(rng.randrange(5)for _ in range(2))
  legs=[]
  for j in range(ell):
   mode=rng.randrange(4)
   mixed=[tuple(rng.randrange(5)for _ in range(2))if mode&1 else z for i in range(q)]
   pure=[tuple(rng.randrange(5)for _ in range(2))if mode&2 else z for i in range(v)]
   legs.append((mixed,pure))
  c=category(const,legs);r=rank(polar(Ps,q,ell,const,legs))
  assert r>=c*R
  checks+=1;rank2+=c==2
# Exhaustive q=1,d2=1 small array character cohort for both leg counts.
for ell in [0,1,2]:
 cts=[0,0,0]
 for a in product(range(5),repeat=1+2*ell):
  legs=[([(a[1+2*j],)],[(a[2+2*j],)]) for j in range(ell)]
  c=category((a[0],),legs);cts[c]+=1
  assert rank(polar([[[1]]],1,ell,(a[0],),legs))>=c
 C=(5-1)+ell*5**2*(5-1)
 assert cts==[1,C,5**(1+2*ell)-1-C]
 exact_count+=sum(cts)
# Actual finite difference computation of full phase, independently of block
# assembly, including mixed linear/constant terms.
phase_checks=0
for q,ell in product([1,2],[1,2]):
 Ps=pencil(1);n=2;K=1+q*ell;v=q*(q+1)//2
 for _ in range(12):
  const=tuple(rng.randrange(5)for i in range(2))
  legs=[([tuple(rng.randrange(5)for i in range(2))for a in range(q)],
         [tuple(rng.randrange(5)for i in range(2))for a in range(v)])for j in range(ell)]
  lins=[[rng.randrange(5)for _ in range(n)]for i in range(2)];c0=[rng.randrange(5)for i in range(2)]
  affine=[rng.randrange(5)for _ in range(n*K)]
  def Q(i,x):return (3*sum(x[a]*Ps[i][a][b]*x[b] for a,b in product(range(n),repeat=2))+sum(a*b for a,b in zip(lins[i],x))+c0[i])%5
  def add(x,y):return tuple((a+b)%5 for a,b in zip(x,y))
  def neg(x):return tuple(-a%5 for a in x)
  def phase(w):
   vs=[tuple(w[n*j:n*(j+1)])for j in range(K)];x=vs[0]
   val=sum(c*Q(i,x)for i,c in enumerate(const))+sum(a*b for a,b in zip(affine,w))
   for j,(mix,pure) in enumerate(legs):
    hs=vs[1+j*q:1+(j+1)*q]
    for b,c in enumerate(mix):
     val+=sum(a*3*(Q(i,add(x,hs[b]))-Q(i,add(x,neg(hs[b])))) for i,a in enumerate(c))
    for (b,d),c in zip([(b,d)for b in range(q)for d in range(b,q)],pure):
     if b==d:val+=sum(a*3*(Q(i,add(x,hs[b]))+Q(i,add(x,neg(hs[b])))-2*Q(i,x))for i,a in enumerate(c))
     else:val+=sum(a*(Q(i,add(x,add(hs[b],hs[d])))-Q(i,add(x,hs[b]))-Q(i,add(x,hs[d]))+Q(i,x))for i,a in enumerate(c))
   return val%5
  M=polar(Ps,q,ell,const,legs);zero=(0,)*(n*K)
  basis=[tuple(int(i==j)for i in range(n*K))for j in range(n*K)]
  f0=phase(zero);values=list(map(phase,basis))
  for i,j in product(range(n*K),repeat=2):
   assert (phase(add(basis[i],basis[j]))-values[i]-values[j]+f0)%5==M[i][j]
   phase_checks+=1
# Rational reserve proof and tunable terminal budget controls (upper bound
# 1/sqrt5 <9/20 used when R is odd).
budget=0;examples=[]
for q,d1,d2,k in product(range(1,6),range(5),range(1,5),[1,2,5,8,12]):
 v=q*(q+1)//2;u=q+v;a=5**d2;R=2*((1+2*q)*d1+(1+u)*d2+k)+1;eps=F(1,5**k)
 for ell in range(3):
  C=a-1+ell*a**(1+q)*(a**v-1);D=a**(1+ell*u)-1-C;assert D>=0
  E=5**((1+ell*q)*d1)*(F(9,20)*F(C,5**((R-1)//2))+F(D,5**R))
  assert E<eps;budget+=1
 if k==8:assert 2*((1+2*q)*d1+(1+2*u)*d2+8)-R==2*u*d2-1
for q,b in [(2,11),(3,48)]:
 for eta in [F(1,100),F(1,1000),F(1,5000)]:
  k=j=1;H=(5**q-1)//4
  while F(1,5**k)>eta*eta/16:k+=1
  while F(H,5**j)>eta/4:j+=1
  eps=F(1,5**k);D=F(H,5**j);mu=(1-eps)/(1+eps)-D
  # exact conservative lower gamma >3eta/10 via sqrt bound 21eta/80.
  assert eps/(1-eps)<=F(21,80)**2*eta*eta
  gamma=eta*mu-F(21,80)*eta-D/4
  assert gamma>3*eta/10 and (1-eps)*gamma>eta/4
  assert F(b,5**q)+eta<=1
  examples.append(dict(q=q,cap=b,eta=str(eta),k=k,j=j))
result={'authenticated_prior_members':members,'shared_pencil_rank_controls':checks,'forced_rank_two_controls':rank2,'exclusive_category_full_small_arrays':exact_count,'actual_phase_polar_difference_entries':phase_checks,'rational_uniform_reserve_controls':budget,'tunable_examples':examples,'scope':'general quadratic flat-star rank reserve and conditional terminal only; no low-density iteration or global claim'}
a=argparse.ArgumentParser();a.add_argument('--compare');o=a.parse_args()
if o.compare:assert result==json.loads(Path(o.compare).read_text())
print(json.dumps(result,indent=2))
