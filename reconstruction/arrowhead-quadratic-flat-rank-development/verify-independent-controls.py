from pathlib import Path
from itertools import product,combinations
from math import prod
from fractions import Fraction as F
from random import Random
from collections import Counter
import hashlib,json,subprocess,sys
P=Path(__file__).parent;B=P.parent
src=P/"primary"
H=lambda b:hashlib.sha256(b).hexdigest()
assert H((src/"SHA256SUMS").read_bytes())=="20f7cd28027bb124ad0bd2e3cea877f21b5c4e298bdec9a622161267ced9d69c"
members=0
for l in (src/"SHA256SUMS").read_text().splitlines():
 h,n=l.split(maxsplit=1);assert H((src/n.strip()).read_bytes())==h;members+=1
expected=json.loads((src/"result.json").read_text());assert expected.pop("authenticated_prior_members")==30
assert json.loads(subprocess.check_output([sys.executable,"-B",str(P/"verify-primary-controls.py")]))==expected
# Independent non-shared support diagonal pencil: retain disjoint support of each nonzero combination.
# Construct actual polynomial via evaluation, recover entire polar matrix by polarization.
rng=Random(74314)
def rank(A):
 A=[list(r)for r in A];n=len(A);m=len(A[0]);r=0
 for j in range(m):
  i=next((i for i in range(r,n)if A[i][j]%5),None)
  if i is None:continue
  A[i],A[r]=A[r],A[i];a=A[r][j]%5
  for i in range(r+1,n):
   b=A[i][j]%5
   if b:A[i]=[(a*x-b*y)%5 for x,y in zip(A[i],A[r])]
  r+=1
  if r==n:break
 return r
checks=Counter()
for R,q,ell in product((1,2),(1,2,3),(0,1,2)):
 n=2*R;N=n*(1+q*ell);v=q*(q+1)//2
 diag=[range(R),range(R,2*R)]
 for trial in range(20):
  # broad cohort includes constant only, mixed-only, pure-only, mixed+pure.
  c=[rng.randrange(5)for _ in range(2)]
  leg=[rng.randrange(4)for _ in range(ell)]
  M=[[[rng.randrange(5)if mode&1 else 0 for _ in range(2)]for j in range(q)]for mode in leg]
  D=[[[rng.randrange(5)if mode&2 else 0 for _ in range(2)]for j in range(v)]for mode in leg]
  linear=[rng.randrange(5)for _ in range(N)];const=rng.randrange(5)
  def phase(x):
   z=const+sum(a*b for a,b in zip(linear,x))
   blocks=[x[j*n:(j+1)*n]for j in range(1+q*ell)];a=blocks[0]
   for k,inds in enumerate(diag):
    z+=3*c[k]*sum(a[i]**2 for i in inds)
    for j in range(ell):
     hh=blocks[1+j*q:1+(j+1)*q]
     z+=sum(M[j][b][k]*sum(a[i]*hh[b][i]for i in inds) for b in range(q))
     for t,(b,d) in enumerate((b,d)for b in range(q)for d in range(b,q)):
      z+=(3 if b==d else 1)*D[j][t][k]*sum(hh[b][i]*hh[d][i]for i in inds)
   return z%5
  basis=[tuple(int(i==j)for i in range(N))for j in range(N)]
  zero=phase((0,)*N);val=list(map(phase,basis))
  A=[[(phase(tuple(x+y for x,y in zip(e,f)))-val[i]-val[j]+zero)%5 for j,f in enumerate(basis)]for i,e in enumerate(basis)]
  flags=[(any(x for c in m for x in c),any(x for c in d for x in c))for m,d in zip(M,D)]
  count=sum(a or b for a,b in flags)
  budget=0 if not any(c) and not count else (1 if count==0 or (count==1 and any(b for a,b in flags)) else 2)
  assert rank(A)>=R*budget
  checks["polar_entries"]+=N*N;checks["phase_ranks"]+=1
  checks["double_rank"]+=budget==2
# Exact weighted census independently over all nonzero/zero support patterns q<=2,
# weights (5^d2-1)^number_nonzero; compare total to closed forms.
for q,ell,d2 in product((1,2),range(3),(1,2,3)):
 v=q*(q+1)//2;u=q+v;a=5**d2;counts=[0,0,0]
 for mask in range(1<<(1+ell*u)):
  flags=[(bool(mask & (((1<<q)-1)<<(1+j*u))),bool(mask & (((1<<v)-1)<<(1+j*u+q)))) for j in range(ell)]
  k=sum(x or y for x,y in flags)
  cat=0 if mask==0 else 1 if k==0 or (k==1 and any(y for x,y in flags)) else 2
  counts[cat]+=(a-1)**mask.bit_count()
 C=a-1+ell*a**(1+q)*(a**v-1)
 assert counts==[1,C,a**(1+ell*u)-1-C]
 checks["weighted_support_masks"]+=1<<(1+ell*u)
# Rational strict budget controls across larger q than producer; use 1/sqrt5 < 9/20
for q,d1,d2,k,ell in product((1,2,3,4,6,10),range(4),(1,2,3),(1,3,8),range(3)):
 v=q*(q+1)//2;u=q+v;a=5**d2;R=2*((1+2*q)*d1+(1+u)*d2+k)+1
 C=a-1+ell*a**(1+q)*(a**v-1)
 D=a**(1+ell*u)-1-C
 assert 0<=C<2*a**(1+u) and D>=0
 eps=F(1,5**k)
 E=5**((1+ell*q)*d1)*(F(9,20)*F(C,5**((R-1)//2))+F(D,5**R))
 assert E<eps
 checks["strict_fourier_budgets"]+=1
# Incidence multiplicity independently via Gaussian quotient count and ordered bases.
for n,q in product(range(2,9),range(2,9)):
 if q>n:continue
 N=5**n;M=5**q;b=prod(M-5**i for i in range(q))
 G=prod(F(5**(n-1)-5**i,5**(q-1)-5**i)for i in range(q-1))
 exact=prod(F(N-5**i,M-5**i)for i in range(1,q))
 assert G==exact and exact.denominator==1 and exact<F(N**(q-1)*(M-1),b)
 checks["flat_multiplicity"]+=1
# Exact covariance bound finite distributions: z∈[0,Delta], max occurs 1_A=0/1 extreme.
for N in range(1,7):
 for A in product((0,1),repeat=N):
  a=F(sum(A),N)
  for z in product((0,1),repeat=N):
   cov=F(sum(x*y for x,y in zip(A,z)),N)-a*F(sum(z),N)
   assert abs(cov)<=a*(1-a);checks["covariance_extreme_controls"]+=1
# eta controls for arbitrary caps including zero and singleton caveat: no input cap existence claimed.
for q in range(2,8):
 for eta in (F(1),F(7,8),F(1,2),F(1,7),F(1,101),F(1,10001)):
  ep=eta**2/16;D=eta/4;mu=(1-ep)/(1+ep)-D
  assert mu>=F(5,8) and ep/(1-ep)<(F(21,80)*eta)**2
  g=eta*mu-F(21,80)*eta-D/4
  assert g>3*eta/10 and (1-ep)*g>eta/4
  Hq=(5**q-1)//4;j=1;k=1
  while F(Hq,5**j)>D:j+=1
  while F(1,5**k)>ep:k+=1
  assert j>=q and F(Hq,5**j)<=D and F(1,5**k)<=ep
  checks["eta_margin_controls"]+=1
assert F(1,15)<F(21,80)**2 and F(4,5)<F(9,10)**2
# Same-degree dependence excluded: nonzero coefficient (1,-1) vanishes for equal polars.
assert rank([[1-1,0],[0,1-1]])==0
checks["dependent_pencil_negative"]+=1
result={"authenticated_primary_members":members,"primary_replay_exact":True,"independent":dict(checks),"scope":"Full arrowhead rank and weighted character counts, exact conditional-star covariance/flat incidence/tunable margins; same-degree dependent polar family outside hypotheses. No inverse, global, Lean."}
print(json.dumps(result,indent=2))
