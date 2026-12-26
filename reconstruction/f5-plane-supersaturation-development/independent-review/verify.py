from pathlib import Path
import csv,itertools,math,hashlib,json,sys,argparse,subprocess,tempfile
D=Path(__file__).resolve().parent;P=D.parent/'Dot-M03-F5PlaneSupersaturation-2026-12-26';H=lambda b:hashlib.sha256(b).hexdigest();a=argparse.ArgumentParser();a.add_argument('--compare',action='store_true');a.add_argument('--compile',action='store_true');o=a.parse_args()
if o.compile:
 with tempfile.TemporaryDirectory()as t:
  exe=Path(t)/'zeta.exe';subprocess.check_call(['g++','-O3','-std=c++20',str(D/'independent-zeta.cpp'),'-o',str(exe)]);assert subprocess.check_output([str(exe)]).replace(b'\r\n',b'\n')==(D/'independent-census.csv').read_bytes().replace(b'\r\n',b'\n')
primary=list(csv.DictReader((P/'plane-census.csv').open()));ind=list(csv.DictReader((D/'independent-census.csv').open()));assert len(primary)==len(ind)==26
V=list(itertools.product(range(5),repeat=2));patterns={};counts={}
for x in V:
 for h in V:
  if h==(0,0):continue
  z=sum(1<<(5*((x[0]+j*h[0])%5)+(x[1]+j*h[1])%5)for j in range(4));patterns[z]=patterns.get(z,0)+1
assert len(patterns)==150 and set(patterns.values())=={4}
for s,(p,q)in enumerate(zip(primary,ind)):
 for key in ('size','distinct_four_sets','ordered_AP','optimal_count','subsets'):assert p[key]==q[key]
 assert int(q['size'])==s and int(q['subsets'])==math.comb(25,s) and int(q['aggregate_four_sets'])==(150*math.comb(21,s-4)if s>=4 else 0)
 for row in(p,q):
  w=int(row['witness_mask']);assert w.bit_count()==s and sum(v for x,v in patterns.items()if w&x==x)==int(row['ordered_AP'])
mins=[int(q['distinct_four_sets'])for q in ind];slopes=[b-a for a,b in zip(mins,mins[1:])];assert sorted(slopes)==slopes;assert max(i for i,m in enumerate(mins)if m==0)==11
# Exact row/column forced XOR model: every choice of dense 2-element row/column sets.
controls=0
for R,C in itertools.product(itertools.combinations(range(5),2),repeat=2):
 S={(x,y)for x,y in V if (x in R)!=(y in C)};assert len(S)==12
 for m in range(1,5):
  J=[sum(x in R and (m*x+b)%5 in C for x in range(5))for b in range(5)];occ=[sum((x,(m*x+b)%5)in S for x in range(5))for b in range(5)];assert sum(J)==4 and 0 in J and occ==[4-2*j for j in J] and max(occ)==4;controls+=1
# Every direction's occupancy profile at size 12 with no singleton and no 4: 4*3+0 vs 2*3+3*2.
prof=[(a,b)for a,b in itertools.product(range(6),repeat=2)if a+b<=5 and 2*a+3*b==12];assert prof==[(0,4),(3,2)]
# Exact plane incidence identity: any n-dimensional affine plane has 600 oriented nonzero pairs; number of planes containing each line equal to (5^(n-1)-1)/4, count all incidence two ways.
inc=0
for n in range(2,26):
 N=5**n;planes=N*(N-1)*(N-5)//(25*24*20);perline=(5**(n-1)-1)//4;assert planes*600==N*(N-1)*perline;inc+=1
# Primary final seal and actual mixed-triangle dependencies.
prior={P:'0662857935a686438151da8a1463831488a4f275fbc291ce4d14cb0c5f7cb41d',D.parent/'Dot-M03-MixedTriangleStability-2026-12-26':'70c8787b5aa3932c2ab443ba2e208df2b53645401582ce574ebdbc85acd1ca96',D.parent/'Dot-M03-MixedTriangleStability-IndependentReview-2026-12-26':'bf2f9f91ff4161a7afc323a2a74c9ea8b39f21a8e54f41be36b3f263ab73fac3'}
member_count=0
for folder,seal in prior.items():
 assert H((folder/'SHA256SUMS').read_bytes())==seal
 for l in (folder/'SHA256SUMS').read_text().splitlines():
  h,n=l.split('  ',1);assert H((folder/n).read_bytes())==h;member_count+=1
assert json.loads(subprocess.check_output([sys.executable,'-B',str(P/'verify.py')]))==json.loads((P/'result.json').read_bytes())
from fractions import Fraction as F
pair=F(1,5);c=F(4,625);a0=F(447,1000);assert a0*a0<pair and c==(1-F(1,25))/150
floor=c*(25*a0-11)/(56*pair+700*c*a0);assert floor==F(1,11788) and 0<floor<F(1,28)
# At claimed floor the exact rational linear lower comparison is equality.
assert 56*floor*pair==c*(25*a0*(1-28*floor)-11)
explicit={0,1,2,5,6,7,10,11,13,17,18};w=sum(1<<x for x in explicit);assert len(explicit)==11 and not any(w&pat==pat for pat in patterns)

out={'primary_census_sha256':H((P/'plane-census.csv').read_bytes()),'independent_census_sha256':H((D/'independent-census.csv').read_bytes()),'subsets':sum(int(x['subsets'])for x in ind),'distinct_AP_masks':len(patterns),'ordered_APs':sum(patterns.values()),'matching_size_minimum_optimum_counts':26,'primary_and_independent_witnesses':52,'convex_slopes':slopes,'r4_F5_plane':11,'xor_rectangle_direction_controls':controls,'plane_incidence_dimensions':inc,'primary_and_prior_manifests':{p.name:h for p,h in prior.items()},'authenticated_members':member_count,'primary_final_checker':'PASS','mixed_triangle_deficit_floor':str(floor),'scope':'Exact F5 plane supersaturation and conditional-on-proved-mixed-triangle-stability finite-density floor; all-dimensional lower bound via uniform affine planes only, no asymptotic density decay or Lean claim.'}
if o.compare:assert out==json.loads((D/'result.json').read_bytes())
else:(D/'result.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print(json.dumps(out,indent=2))
