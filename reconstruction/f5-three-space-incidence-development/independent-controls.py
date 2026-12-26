from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
import hashlib,csv,json,math,subprocess,sys
D=Path(__file__).resolve().parent;P=D;members=37 # historical authenticated member count
def csvrows(p):return list(csv.DictReader(p.open(encoding='utf-8-sig')))
joint=csvrows(D/'independent-joint.csv');free=csvrows(D/'independent-free.csv')
assert joint==csvrows(P/'plane-joint-profile.csv') and free==csvrows(P/'plane-t3-profiles.csv')
profiles=[tuple(map(int,row.values())) for row in joint];u=[0]*12
for row in free:
 s,t,c=map(int,row.values());u[s]=max(u[s],t)
assert u==[0,0,0,1,1,2,4,6,7,10,13,16]
assert sum(c for s,m,lo,hi,c in profiles)==2**25
# Independent sorted partitions by recursive remaining-sum range.
def partitions(total,k=5,lo=0,hi=25):
 if k==0:
  if total==0:yield ()
  return
 for x in range(max(lo,total-(k-1)*hi),min(hi,total//k)+1):
  for tail in partitions(total-x,k-1,x,hi):yield (x,)+tail
class49=[]
for x in partitions(49,hi=11):
 z=6430+sum(6*math.comb(s,3)-5*u[s]-22*s*(s-1) for s in x)
 assert z>=0;class49.append(z)
assert class49==[0,15,26,16,38,24,14,20,10,0]
for s in range(50,56):
 assert 155*121-21*31*s+6*s*(s-1)>31*(55-s)**2
assert 22*6*49*48-31*6430-6*math.comb(49,3)==590
dualchecks=0;L=[0]*126
for r in json.loads((P/'lp-dual-certificates.json').read_text()):
 a=r['size'];w=r['dual'];den=r['denominator'];assert den>0 and len(w)==29
 c=0
 for s,m,lo,hi,_ in profiles:
  for t in set([lo,hi]):
   assert w[s+1]+w[27]*s*(s-1)+w[28]*(6*math.comb(s,3)-5*t)<=den*m
   c+=1
 for b in partitions(a):
  assert w[0]<=sum(w[s+1] for s in b);c+=1
 assert c==r['checked_columns'];dualchecks+=c
 val=F(31*w[0]+6*a*(a-1)*w[27]+6*math.comb(a,3)*w[28],6*den)
 L[a]=math.ceil(val);assert L[a]==r['distinct_AP_lower']
assert L[49:66]==[2,3,5,9,12,16,18,23,29,35,42,49,59,69,80,90,102]
mins={s:min(m for ss,m,lo,hi,c in profiles if ss==s)for s in range(26)}
for s in range(66,126):
 L[s]=max(math.ceil(F(L[k]*math.comb(s,4),math.comb(k,4))) for k in range(49,66))
for s in range(126):
 k,r=divmod(s,5);y=F(mins[k])if r==0 else F((5-r)*mins[k]+r*mins[k+1],5)
 L[s]=max(L[s],math.ceil(F(155,6)*y))
L[125]=3875
rec=json.loads((P/'primary-receipt.json').read_text())
assert L==rec['all_n3_cardinality_lower_bounds']
# Validate given convex nodes against independent all-integer minorants and
# increasing slope. No recomputation via producer hull algorithm.
nodes=rec['convex_envelope_nodes'];slopes=[]
for (a,b),(c,d) in zip(nodes,nodes[1:]):
 assert b==L[a] and d==L[c]
 slope=F(d-b,c-a)
 assert all(F(b)+slope*(x-a)<=L[x] for x in range(a,c+1))
 assert all(y>=max(0,F(3,2)*(x-48),5*x-257) for x,y in [(a,b),(c,d)])
 slopes.append(slope)
assert all(x<y for x,y in zip(slopes,slopes[1:]))
# Independent 3-space planes and lines by normal/direction canonical projective
# vectors; bitmask witness and removal checks from actual re-add tests.
V=list(product(range(5),repeat=3));index={x:i for i,x in enumerate(V)}
DIRECTIONS=[x for x in V if any(x) and next(a for a in x if a)!=0 and next(a for a in x if a)==1]
assert len(DIRECTIONS)==31
planes=[];lines=set()
for v in DIRECTIONS:
 for b in range(5):
  planes.append(sum(1<<i for i,x in enumerate(V) if sum(a*c for a,c in zip(v,x))%5==b))
 for x in V:
  lines.add(sum(1<<index[tuple((a+j*b)%5 for a,b in zip(x,v))] for j in range(5)))
assert len(planes)==155 and len(set(planes))==155 and len(lines)==775
points=[int(x) for x in (P/'witness.csv').read_text().strip().split(',')[1:]]
assert len(set(points))==42
mask=sum(1<<i for i in points)
assert max((mask&l).bit_count() for l in lines)==3
# Actual planes point-pair incidence exact.
for i in range(125):assert sum((p>>i)&1 for p in planes)==31
pairs=0
for i,j in combinations(range(125),2):
 m=(1<<i)|(1<<j);assert sum((p&m)==m for p in planes)==6;pairs+=1
# Direct re-add after removals: no producer blocking formula.
incident={p:[l for l in lines if l>>p&1] for p in range(125)}
outside=[x for x in range(125) if not(mask>>x&1)]
local=Counter()
for i,j in combinations(points,2):
 rem=mask^(1<<i)^(1<<j)
 admiss=[x for x in outside if all((rem&l).bit_count()<3 for l in incident[x])]
 local[len(admiss)]+=1
assert local=={0:825,1:36}
# All ordered pairs actual witness.
assert not any(all(mask>>index[tuple((a+j*b)%5 for a,b in zip(x,h))]&1 for j in range(4))for x in V for h in V if any(h))
c=F(4,15625);p=F(1,5);q=F(447,1000)
assert c==(1-F(1,125))/3875 and q*q<p
floor=c*(625*q-257)/(56*p+28*c*625*q)
assert floor==F(179,412580) and floor/F(1,11788)==F(179,35)
subprocess.check_call([sys.executable,'-B',str(P/'primary-controls.py'),'--compare'],stdout=subprocess.DEVNULL)
print(json.dumps({'authenticated_source_members':members,'independent_gray_full_subsets':2**25,'joint_profile_matches':len(joint),'AP_free_profile_matches':len(free),'independent_dual_columns':dualchecks,'all_cardinality_minorants':len(L),'hull_nodes':len(nodes),'plane_pair_incidence_checks':pairs,'witness_lines':len(lines),'witness_ordered_pairs':125*124,'direct_two_removal_counts':dict(local),'mixed_deficit':str(floor),'original_replay':'PASS','scope':'rigorous finite lower bounds and bracket; no exact three-space optimum or global density decay'},indent=2))
