from fractions import Fraction as F
import csv,math,json,sys,pathlib
p=pathlib.Path(__file__).resolve().parent
rows=list(csv.DictReader((p/'plane-census.csv').open(encoding='utf-8-sig')));assert len(rows)==26
L=[{5*x+y for y in range(5)} for x in range(5)]+[{5*x+(m*x+b)%5 for x in range(5)} for m in range(5) for b in range(5)]
assert len({frozenset(l) for l in L})==30
A11={0,1,2,5,6,7,10,11,13,17,18};assert len(A11)==11 and max(len(A11&l) for l in L)==3
pts=range(25); V=lambda i:(i//5,i%5); idx=lambda x,y:5*(x%5)+y%5
aps=[tuple(idx(V(a)[0]+j*V(h)[0],V(a)[1]+j*V(h)[1]) for j in range(4)) for a in pts for h in pts if h]
assert len(aps)==600 and len(set(map(frozenset,aps)))==150
assert all(sum(frozenset(a)==b for a in aps)==4 for b in set(map(frozenset,aps)))
mins=[];counts=[]
for i,r in enumerate(rows):
    s=int(r['size']);assert s==i
    A={x for x in pts if int(r['witness_mask'])>>x&1};assert len(A)==s
    m=int(r['distinct_four_sets']);assert sum(math.comb(len(l&A),4) for l in L)==m
    assert sum(set(a)<=A for a in aps)==4*m==int(r['ordered_AP'])
    assert int(r['subsets'])==math.comb(25,s);assert 0<int(r['optimal_count'])<=int(r['subsets'])
    mins.append(m);counts.append(int(r['optimal_count']))
slopes=[b-a for a,b in zip(mins,mins[1:])];assert slopes==sorted(slopes);assert mins[11]==0 and mins[12]==1
# Rational illustrative lower defect at p=1/5, n>=2, lower sqrt(p) by 447/1000.
pair=F(1,5);a=F(447,1000);c=F(4,625);assert a*a<pair
bound=c*(25*a-11)/(56*pair+28*c*25*a);assert bound>0
print(json.dumps({'status':'PASS','witness_rows':len(rows),'ordered_progressions':len(aps),'distinct_sets':150,'total_subsets':sum(int(r['subsets']) for r in rows),'minima':mins,'slopes':slopes,'r4_F5_2':11,'p_one_fifth_explicit_defect_lower':str(bound),'scope':'Witness and convexity independently verified, Gray census provides finite exact minimization; analytic r4 proof and conditional transfer separate.'},indent=2))