from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement as cr,product
from collections import Counter,defaultdict
import csv,math,json,hashlib,subprocess,tempfile,argparse
D=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest();ap=argparse.ArgumentParser();ap.add_argument('--compile',action='store_true');ap.add_argument('--compare',action='store_true');o=ap.parse_args()
pins=json.loads((D/'primary-receipt.json').read_bytes())['prior_manifests'];members=22 # authenticated historical predecessor member count
if o.compile:
 with tempfile.TemporaryDirectory()as t:
  for src,result in [('plane-profile.cpp','plane-t3-profiles.csv'),('plane-triple-zeta.cpp','plane-joint-profile.csv')]:
   e=Path(t)/'run.exe';subprocess.check_call(['g++','-O3','-std=c++20',str(D/src),'-o',str(e)]);p=subprocess.run([str(e)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True);assert p.stdout.replace(b'\r\n',b'\n')==(D/result).read_bytes().replace(b'\r\n',b'\n')
   if src=='plane-profile.cpp':assert p.stderr.replace(b'\r\n',b'\n')==(D/'direction-profiles.txt').read_bytes().replace(b'\r\n',b'\n')
rows=list(csv.DictReader((D/'plane-joint-profile.csv').open()));profiles=[];ct=Counter();mmin={};zeromax={};zeroct={};total4=Counter()
for row in rows:
 s,m,lo,hi,c=map(int,row.values());assert 0<=lo<=hi<=300 and c>0;ct[s]+=c;mmin[s]=min(m,mmin.get(s,151));total4[s]+=m*c
 if m==0:zeromax[s]=hi;zeroct[s]=c
 profiles.extend((s,m,t)for t in sorted(set([lo,hi])))
assert len(rows)==170 and sum(ct.values())==2**25 and all(ct[s]==math.comb(25,s)for s in range(26)) and all(total4[s]==(150*math.comb(21,s-4)if s>=4 else 0)for s in range(26))
prior=list(csv.DictReader((D/'prior-plane-census.csv').open()));assert [mmin[s]for s in range(26)]==[int(r['distinct_four_sets'])for r in prior]
hi=[0,0,0,1,1,2,4,6,7,10,13,16];assert [zeromax[s]for s in range(12)]==hi
ct2=Counter();hi2=Counter()
for row in csv.DictReader((D/'plane-t3-profiles.csv').open()):
 s,t,c=map(int,row.values());ct2[s]+=c;hi2[s]=max(hi2[s],t)
assert ct2==zeroct and dict(hi2)==zeromax and all(ct2[s]==int(prior[s]['optimal_count'])for s in range(12))
# Every a>=50 through55 contradicts the squared-deficit bound; a=49 exact ten class profiles.
for a in range(50,56):assert 155*121-21*31*a+6*a*(a-1)>31*(55-a)**2
class49=[]
for x in cr(range(12),5):
 if sum(x)!=49:continue
 q=6*sum(math.comb(s,3)for s in x)-5*sum(hi[s]for s in x)-22*sum(s*(s-1)for s in x)+6430;assert q>=0;class49.append([list(x),q])
assert len(class49)==10 and 22*6*49*48-31*6430-6*math.comb(49,3)==590
# Exact rational dual certificates, with all columns (both endpoints of each collinear-triple interval).
cert=json.loads((D/'lp-dual-certificates.json').read_bytes());assert [c['size']for c in cert]==list(range(49,66));dualchecks=0;bounds=[0]*49
for c in cert:
 a=c['size'];v=c['dual'];d=c['denominator'];assert len(v)==29 and d>0;part=[x for x in cr(range(26),5)if sum(x)==a]
 def check(x,m):
  global dualchecks
  assert sum(q*z for q,z in zip(v,x))<=d*m;dualchecks+=1
 for s,m,t in profiles:check([0]+[int(i==s)for i in range(26)]+[s*(s-1),6*math.comb(s,3)-5*t],m)
 for x in part:check([1]+[-x.count(i)for i in range(26)]+[0,0],0)
 assert len(profiles)+len(part)==c['checked_columns'];rhs=[31]+[0]*26+[6*a*(a-1),6*math.comb(a,3)];b=F(sum(x*y for x,y in zip(rhs,v)),d);assert str(b)==c['plane_count_lower'];l=math.ceil(b/6);assert l==c['distinct_AP_lower'];bounds.append(l)
assert bounds[49:66]==[2,3,5,9,12,16,18,23,29,35,42,49,59,69,80,90,102]
# Pair/point uniformity and subset averaging give all s>=66 finite lower bounds.
m=bounds.copy()
for s in range(66,126):m.append(max(math.ceil(F(bounds[k]*math.comb(s,4),math.comb(k,4)))for k in range(49,66)))
for s in range(126):
 j,r=divmod(s,5);v=F(mmin[j])if not r else F((5-r)*mmin[j]+r*mmin[j+1],5);m[s]=max(m[s],math.ceil(F(155,6)*v))
m[125]=3875
hull=[]
for x,y in enumerate(m):
 while len(hull)>=2 and F(hull[-1][1]-hull[-2][1],hull[-1][0]-hull[-2][0])>=F(y-hull[-1][1],x-hull[-1][0]):hull.pop()
 hull.append((x,y))
for x,y in hull:assert y==m[x] and y>=max(F(3,2)*(x-48),5*x-257,0)
for i,((a,b),(c,d))in enumerate(zip(hull,hull[1:])):
 for x in range(a,c+1):assert F(b)+F((d-b)*(x-a),c-a)<=m[x]
 if i:assert F(d-b,c-a)>F(b-hull[i-1][1],a-hull[i-1][0])
# Explicit 42 witness verified all lines and all ordered proper progressions, and local two-removal isolation.
raw=list(map(int,(D/'witness.csv').read_text().strip().split(',')));V=list(product(range(5),repeat=3));A={V[i]for i in raw[1:]};assert len(A)==raw[0]==42
lines={frozenset(tuple((x[k]+j*h[k])%5 for k in range(3))for j in range(5))for x in V for h in V if any(h)};assert len(lines)==775 and max(len(A&l)for l in lines)==3
ordered=sum(all(tuple((x[k]+j*h[k])%5 for k in range(3))in A for j in range(4))for x in V for h in V if any(h));assert ordered==0
blocked={x:[l&A for l in lines if x in l and len(A&l)==3]for x in V if x not in A};local=Counter()
for rem in combinations(A,2):
 R=set(rem);C=[x for x,bs in blocked.items()if all(R&l for l in bs)];local[len(C)]+=1
assert local=={0:825,1:36}
c=F(124,125*3875);p=F(1,5);q=F(447,1000);floor=c*(625*q-257)/(56*p+28*c*625*q);assert floor==F(179,412580) and floor/F(1,11788)==F(179,35) and floor<F(1,28)
out={'status':'PASS','prior_manifests':pins,'authenticated_members':members,'double_zeta_total':sum(ct.values()),'joint_profile_rows':len(rows),'AP_free_plane_counts':dict(ct2),'max_collinear_triples_on_free_plane':hi,'49_parallel_class_margins':class49,'49_dual_contradiction':590,'r4_F5_3_lower_upper':[42,48],'witness_all_proper_pairs_checked':125*124,'witness_all_lines_checked':len(lines),'witness_2_removal_individual_addition_counts':dict(sorted(local.items())),'LP_checked_columns_total':dualchecks,'n3_distinct_AP_lower_49_65':bounds[49:66],'all_n3_cardinality_lower_bounds':m,'convex_envelope_nodes':[list(x)for x in hull],'mixed_p_one_fifth_n_ge3_deficit':str(floor),'ratio_to_old':str(floor/F(1,11788)),'scope':'Finite F5^3 lower/witness and exact upper dual; table gives rigorous lower bounds, not exact minima. Affine 3-flat Jensen and finite-density mixed repair only, no Lean/global decay.'}
assert json.loads(json.dumps(out))==json.loads((D/'primary-receipt.json').read_bytes())
print(json.dumps(out))
