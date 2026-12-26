from pathlib import Path
from itertools import combinations_with_replacement as cr
from math import comb,lcm,gcd
from fractions import Fraction as F
import csv,json,numpy as np
from scipy.optimize import linprog
P=Path(__file__).resolve().parent;prof=[]
for r in csv.DictReader((P/'plane-joint-profile.csv').open()):
 s,m,lo,hi,c=map(int,r.values());prof.extend((s,m,t)for t in sorted(set([lo,hi])))
out=[]
for a in range(49,66):
 parts=[x for x in cr(range(26),5)if sum(x)==a];V=[];cost=[];rhs=[31]+[0]*26+[6*a*(a-1),6*comb(a,3)]
 for s,m,t in prof:V.append([0]+[int(i==s)for i in range(26)]+[s*(s-1),6*comb(s,3)-5*t]);cost.append(m)
 for x in parts:V.append([1]+[-x.count(i)for i in range(26)]+[0,0]);cost.append(0)
 z=linprog(cost,A_eq=np.array(V).T,b_eq=rhs,bounds=(0,None),method='highs');assert z.success
 y=[F(float(t)).limit_denominator(10**6)for t in z.eqlin.marginals];d=lcm(*(x.denominator for x in y));v=[int(x*d)for x in y];assert all(sum(q*c for q,c in zip(v,col))<=d*m for col,m in zip(V,cost));num=sum(x*y0 for x,y0 in zip(rhs,v));bound=F(num,6*d);ceil=-(-bound.numerator//bound.denominator)
 out.append(dict(size=a,denominator=d,dual=v,checked_columns=len(V),plane_count_lower=str(F(num,d)),distinct_AP_lower=ceil))
(P/'lp-dual-certificates.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8');print([(x['size'],x['distinct_AP_lower'])for x in out])
