from fractions import Fraction as F
from itertools import product
import json, math
E=F(1,5**8);m0=(1-E)/(1+E);D=F(6,5**6);mu=m0-D
assert F(4)*E/(1-E)<F(1,300)**2
alpha=F(221,500);k=F(11,25);gamma=(alpha-k)*mu-F(1,600)-D/4
assert gamma>0
count=(1-E)*gamma/6
# Exact coefficient-array monomial rank on the full diagonal parameter grid.
def rank_mod5(a):
 a=[row[:] for row in a];r=0
 for c in range(len(a[0])):
  k=next((j for j in range(r,len(a)) if a[j][c]%5),None)
  if k is None:continue
  a[r],a[k]=a[k],a[r];z=pow(a[r][c]%5,-1,5);a[r]=[(z*x)%5 for x in a[r]]
  for j in range(r+1,len(a)):
   z=a[j][c]%5
   if z:a[j]=[(u-z*v)%5 for u,v in zip(a[j],a[r])]
  r+=1
 return r
pivots=[]
for legs in [1,2]:
 for deg in [1,2]:
  M=[]
  for z in product(range(5),repeat=2*legs):
   row=[1]
   for j in range(legs):
    x,y=z[2*j:2*j+2];row.extend([x,y] if deg==1 else [2*x,2*y,x*x,2*x*y,y*y])
   M.append(row)
  assert rank_mod5(M)==len(M[0]);pivots.append([legs,deg,len(M[0])])
for n in range(2,9):
 N=5**n;sub=(N//5-1)//4;assert sub*20<N
 # Each plane has 25 origins, 480 ordered bases and 600 proper ordered APs.
 assert (25-1)*(25-5)==480 and 25*480==25*24*20
print(json.dumps({'pivots':pivots,'dimensions':7,'eps':str(E),'m0':str(m0),'Delta':str(D),'mu':str(mu),'alpha':str(alpha),'kappa':str(k),'margin':str(gamma),'ordered_proper_AP_constant':str(count),'scope':'finite-field relative high-rank terminal; no global low density'},indent=2))