from pathlib import Path
from fractions import Fraction as F
from itertools import product
from random import Random
import hashlib,subprocess,sys,json,csv
A=Path(__file__).resolve().parent.parent;P=A/'Dot-M03-QuadraticPlaneTerminal-2026-12-26'
pins=[(P,'3d6e0e1ce7af2ea1801dd393b43fd94c4f8ed66eebaad15df7961d62ed604c5a'),(A/'Dot-M03-F5PlaneSupersaturation-2026-12-26','0662857935a686438151da8a1463831488a4f275fbc291ce4d14cb0c5f7cb41d'),(A/'Dot-M03-F5PlaneSupersaturation-IndependentReview-2026-12-26','28b0f87ba48e11f6fb98bb3038326710d58b8d5f9c531b7c419d51178bf076b1'),(A/'Dot-M04-PlaneStarTerminal-2026-12-26','b1fb77a4caa91ba85c948e13cdba3b1c7ee022477b000552a6ac7f1d959fd454'),(A/'Dot-M04-PlaneStarTerminal-IndependentReview-2026-12-26','17635dc9e637494cccc87cd7b59165b56a615959201ea215d9942b9b738976ef')]
members=0
for path,expected in pins:
 assert hashlib.sha256((path/'SHA256SUMS').read_bytes()).hexdigest()==expected,(path,expected)
 for line in (path/'SHA256SUMS').read_text().splitlines():
  h,n=line.split('  ',1);assert hashlib.sha256((path/n).read_bytes()).hexdigest()==h;members+=1
assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify.py')],text=True))==json.loads((P/'result.json').read_text())
rng=Random(3142)
def add(a,b):return tuple((x+y)%5 for x,y in zip(a,b))
def mul(c,a):return tuple(c*x%5 for x in a)
def rank(M):
 M=[list(row) for row in M];r=0
 for j in range(len(M[0])):
  i=next((i for i in range(r,len(M)) if M[i][j]%5),None)
  if i is None:continue
  M[i],M[r]=M[r],M[i]
  z=pow(M[r][j]%5,-1,5);M[r]=[z*v%5 for v in M[r]]
  for i in range(r+1,len(M)):
   z=M[i][j];M[i]=[(a-z*b)%5 for a,b in zip(M[i],M[r])]
  r+=1
 return r
# Independent bracket nonvanishing using small {0,1,2}^k grid and direct
# expansion formula coefficients. The proof is polynomial evaluation, not samples.
brackets=0
for legs in [0,1,2]:
 for deg in [1,2]:
  for _ in range(150):
   k=1+legs*(2 if deg==1 else 5)
   c=[rng.randrange(5) for i in range(k)]
   if not any(c):c[0]=1
   found=False
   for z in product(range(3),repeat=2*legs):
    terms=[1]
    for j in range(legs):
     x,y=z[2*j:2*j+2];terms+=([x,y] if deg==1 else [2*x,2*y,x*x,2*x*y,y*y])
    if sum(x*y for x,y in zip(c,terms))%5:found=True;break
   assert found;brackets+=1
# Exact quadratic Gauss squared magnitudes in Z[zeta5]; reduce counts by
# the cyclotomic relation and compare to polar matrix rank.
gauss=0
for n in [1,2,3]:
 V=list(product(range(5),repeat=n));N=len(V)
 for _ in range(80):
  M=[[rng.randrange(5) for j in range(n)] for i in range(n)];lin=[rng.randrange(5) for i in range(n)]
  r=rank([[(M[i][j]+M[j][i])%5 for j in range(n)] for i in range(n)])
  counts=[0]*5
  for x in V:
   t=(sum(x[i]*M[i][j]*x[j] for i in range(n) for j in range(n))+sum(a*b for a,b in zip(lin,x)))%5
   counts[t]+=1
  corr=[sum(counts[k]*counts[(k-j)%5] for k in range(5)) for j in range(5)]
  assert len(set(corr[1:]))==1
  val=corr[0]-corr[1];assert val in (0,N*N//5**r)
  gauss+=1
# Actual low-rank quadratic atom in F5^3 (Q=x0*x1=0), not numerical
# certification of stated high-rank sufficient bound. Check star identities and
# plane weighting by direct incidence.
V=list(product(range(5),repeat=3));N=len(V);W=[x for x in V if x[0]*x[1]%5==0];Wset=set(W)
linspan={h:{mul(c,h) for c in range(5)} for h in V};Zraw={};Yraw={};planes=set()
for x in W:
 Zraw[x]=Yraw[x]=0
 for a,b in product(V,repeat=2):
  # Nonconstant coefficients of Q(x+u*a+v*b) zero
  if any(t%5 for t in (x[0]*a[1]+x[1]*a[0],x[0]*b[1]+x[1]*b[0],a[0]*a[1],a[0]*b[1]+a[1]*b[0],b[0]*b[1])):continue
  Zraw[x]+=1
  if a==(0,0,0) or b in linspan[a]:continue
  Yraw[x]+=1
  plane=frozenset(add(x,add(mul(i,a),mul(j,b))) for i,j in product(range(5),repeat=2))
  assert len(plane)==25 and plane<=Wset;planes.add(plane)
assert sum(Yraw.values())==len(planes)*25*480
assert all(Yraw[x]==480*sum(x in p for p in planes) for x in W)
Z=[F(5**5*Zraw[x],N*N) for x in W];Y=[F(5**5*Yraw[x],N*N) for x in W]
z=[a-b for a,b in zip(Z,Y)]
assert all(0<=a<=F(6*5**5,N) for a in z)
tau0=F(len(W),N);tau1=F(sum(Zraw.values()),N**3);tau2=F(sum(v*v for v in Zraw.values()),N**5)
assert sum((v-1)**2 for v in Z)/len(W)==(5**10*tau2-2*5**5*tau1+tau0)/tau0
meanY=sum(Y)/len(W)
covcontrols=0
for _ in range(80):
 subset={x for x in W if rng.randrange(3)!=0};a=F(len(subset),len(W))
 if a in (0,1):continue
 mean_occ=F(sum(len(subset&p) for p in planes),25*len(planes))
 assert mean_occ==sum(y for x,y in zip(W,Y) if x in subset)/len(W)/meanY
 meanZ=sum(Z)/len(W);mean_z=sum(z)/len(W)
 covZ=sum((int(x in subset)-a)*(v-meanZ) for x,v in zip(W,Z))/len(W)
 covz=sum((int(x in subset)-a)*(v-mean_z) for x,v in zip(W,z))/len(W)
 cond= sum(v for x,v in zip(W,z) if x in subset)/len(subset)-sum(v for x,v in zip(W,z) if x not in subset)/(len(W)-len(subset))
 assert covz==a*(1-a)*cond and abs(covz)<=a*(1-a)*max(z)
 assert covZ**2<=a*(1-a)*sum((v-meanZ)**2 for v in Z)/len(W)
 covcontrols+=1
# Exact constant and affine plane multiplicity independently.
eps=F(1,390625);Delta=F(6,15625);mu=(1-eps)/(1+eps)-Delta
gamma=(F(221,500)-F(11,25))*mu-F(1,600)-Delta/4
assert 4*eps/(1-eps)<F(1,90000) and gamma==F(2165732107,9155296875000)
assert (1-eps)*gamma/6==F(17624727886766,447035980224609375)
assert F(80,25*480)==F(1,150) and F(80,480)==F(1,6)
inc=0
for n in range(2,51):
 N=5**n;ambient_planes=N*(N-1)*(N-5)//(25*24*20);perline=(N//5-1)//4
 assert ambient_planes*600==N*(N-1)*perline and 20*perline<N
 inc+=1
print(json.dumps({'authenticated_source_members':members,'bracket_nonzero_controls':brackets,'exact_gauss_controls':gauss,'actual_atom_points':len(W),'actual_contained_planes':len(planes),'star_pairs_checked':len(W)*125**2,'actual_weighted_covariance_controls':covcontrols,'ambient_incidence_dimensions':inc,'primary_exact_replay':'PASS','scope':'high-rank relative plane terminal; actual low-rank toy only validates incidence identities, not theorem rank sufficient bound'},indent=2))
