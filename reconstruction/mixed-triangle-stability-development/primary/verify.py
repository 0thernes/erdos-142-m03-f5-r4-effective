from itertools import combinations_with_replacement
from pathlib import Path
import json

def census(n):
    pairs=list(combinations_with_replacement(range(n),2));allsets=list(range(1<<n));sizes=[s.bit_count() for s in allsets]
    total=positive=equality=0; min_strict=None; max_edits=0; transfer=0
    for bits in range(1<<len(pairs)):
        rows=[0]*n
        for b,(i,j) in enumerate(pairs):
            if bits>>b&1: rows[i]|=1<<j;rows[j]|=1<<i
        E=sum(r.bit_count() for r in rows)
        T=sum((rows[i]&rows[j]).bit_count() for i in range(n) for j in range(n) if rows[i]>>j&1)
        assert T*T<=E**3
        best=None; S=0
        for s,sz in zip(allsets,sizes):
            inside=sum((rows[i]&s).bit_count() for i in range(n) if s>>i&1)
            edit=E+sz*sz-2*inside
            if best is None or edit<best:best,S=edit,s
        assert best>=0
        # 28(E - T/sqrt(E)) >= best, squared without floating arithmetic.
        if E:
            lhs=28*E-best;assert lhs>=0 and lhs*lhs*E >=(28*T)**2
            positive+=1
            if T*T==E**3:assert best==0;equality+=1
            if best: max_edits=max(max_edits,best)
        else:assert best==0
        if n==5:
            f=lambda x,y: (rows[x]>>y)&1
            g=lambda x,y: (S>>x&1)*(S>>y&1)
            dk=sum(f(x,(x+h)%5)*f((x+2*h)%5,(x+3*h)%5) for x in range(5) for h in range(1,5))
            da=sum(g(x,(x+h)%5)*g((x+2*h)%5,(x+3*h)%5) for x in range(5) for h in range(1,5))
            assert abs(da-dk)<=2*best
            transfer+=1
        total+=1
    return dict(n=n,graphs=total,positive_edge_graphs=positive,exact_saturation_cases=equality,largest_minimal_edit=max_edits,proper_AP_transfer_checks=transfer)
if __name__=='__main__':
    data={'status':'PASS','graphs':[census(n) for n in range(1,6)],'scope':'All symmetric binary kernels with loops through 5 vertices; exact squared inequalities, not a proof of the universal theorem.'}
    print(json.dumps(data,indent=2))