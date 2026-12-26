from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,sys,hashlib,math
A=Path(__file__).resolve().parent.parent
P=A/'Dot-M03-SparseNearCliqueDiagonalBarrier-2026-12-26'
pins={'Dot-M03-SparseNearCliqueDiagonalBarrier-2026-12-26':'f4cabea0267c0c7d3e8fec01fc7ed0e8401645bbcced7fd754ccc5b9f42ca210','Dot-M03-DiagonalKelleyIntegrabilityBarrier-2026-12-26':'ef8097b61b1415e56c9b570de916531bcb5e1c81b7a7f386f4fdc67e3239133f','Dot-M03-DiagonalKelleyIntegrabilityBarrier-IndependentReview-2026-12-26':'3a3ba585b4f8a2de66bc9dde57996f5a2b8758fe9b853d0b5d7f8eef245f8643','Dot-M03-MixedTriangleStability-2026-12-26':'70c8787b5aa3932c2ab443ba2e208df2b53645401582ce574ebdbc85acd1ca96','Dot-M03-MixedTriangleStability-IndependentReview-2026-12-26':'bf2f9f91ff4161a7afc323a2a74c9ea8b39f21a8e54f41be36b3f263ab73fac3'}
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();num=0
for name,h in pins.items():
 p=A/name;assert H(p/'SHA256SUMS')==h
 for row in (p/'SHA256SUMS').read_text().splitlines():
  h,n=row.split(maxsplit=1);assert H(p/n)==h;num+=1
# Independent rational constants using uniform worst-case values.
acount=0
for q in range(5,251):
 a=F(1,q);beta=a*a*(1-3*a*a+2*a**3);eps=a*a/100;inv=a**3/100
 assert beta>=F(22,25)*a*a and (1-inv)*(1-eps)*beta>=F(4,5)*a*a
 assert a*a-beta+(4*eps+inv)*a*a<=4*a**4
 assert a*a-beta-3*eps*a*a-(1+eps)*a*inv>=F(5,2)*a**4
 assert 4*a**3<(1-eps)*a/4 and (1+eps)**2<=F(21,20)
 assert (3*eps+eps**2)/(1-eps)**2<=4*eps
 acount+=1
# Direct physical AP test over all x,h, independent pair construction.
receipt=json.loads((P/'result.json').read_bytes())['finite_actual_example'][0]
V=list(product(range(5),repeat=3));N=len(V);S=[V[j]for j in receipt['points']];As=set(S)
def add(x,h,k=1):return tuple((u+k*v)%5 for u,v in zip(x,h))
def K(x,y):
 if x not in As or y not in As:return False
 if x==y:return True
 h=tuple((v-u)%5 for u,v in zip(x,y));return sum(add(x,h,k)in As for k in range(5))<=3
p=sum(K(x,y)for x,y in product(S,repeat=2));e=len(S)**2-p
t=sum(K(x,y) and K(y,z) and K(z,x)for x,y,z in product(S,repeat=3))
ap=D=checks=0
for x,h in product(V,repeat=2):
 if not any(h):continue
 a,b,c,d=[add(x,h,i)for i in range(4)]
 ap+=all(z in As for z in (a,b,c,d));D+=K(a,b)and K(c,d);checks+=1
assert D==0
degrees=[sum(not K(x,y)for y in S)for x in S];md=max(degrees)
for key,value in [('p',F(p,N*N)),('edit',F(e,N*N)),('triangle',F(t,N**3)),('proper_AP',F(ap,N*N)),('max_deleted_degree',F(md,N))]:assert value==F(receipt[key])
# Exhaust every S-subclique by adjacency-mask recurrence for distance.
adj=[sum(int(K(x,y))<<j for j,y in enumerate(S))for x in S]
M=1<<len(S);inside=[0]*M;best=None;bestn=0
for s in range(M):
 if s:
  bit=s&-s;j=bit.bit_length()-1;rest=s^bit
  inside[s]=inside[rest]+1+2*(adj[j]&rest).bit_count()
 d=p+s.bit_count()**2-2*inside[s]
 if best is None or d<best:best=d;bestn=1
 elif d==best:bestn+=1
assert best==e and bestn==1 and p+len(S)**2-2*inside[-1]==e
# Pairwise event intersection independently in finite example.
triple_overlap=sum(sum(not K(x,y)for y in S)**2 for x in S)
assert 3*len(S)*e-3*triple_overlap<=len(S)**3-t<=3*len(S)*e
assert triple_overlap<=md*e and md*4<len(S)
out={'pins':pins,'authenticated_members':num,'worst_case_constant_controls':acount,'direct_proper_pair_checks':checks,'finite_example':{'points':len(S),'retained_edges':p,'removed_edges':e,'triangles':t,'proper_AP':ap,'D':D,'max_deleted_degree':md,'overlap':triple_overlap,'nearest_subclique_count':M,'unique_min_edit':best},'scope':'analytic synthetic pair kernel, finite illustration only; no actual AP-free set'}
if '--compare' in sys.argv:assert out==json.loads((Path(__file__).parent/'result.json').read_bytes())
else:print(json.dumps(out,indent=2))
