"""Exact balanced five-symbol comparison with three coordinates."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product

from verify_fibers import compiled_lower_bounds, signed_lower_components
from verify_ternary import BITS, SCALE, log_range, ratio
from verify_ternary_three_coordinates import (
    prepare_differences, profile, quadratic_numerator, value_and_derivative,
)


def bounded_heights(q, size):
    rows=tuple(tuple(reversed(row)) for row in combinations_with_replacement(range(q+1),q))
    row_sizes=tuple(map(sum,rows))
    allowed=[tuple(i for i,row in enumerate(rows) if all(a<=b for a,b in zip(row,upper)))
             for upper in rows]

    @lru_cache(maxsize=None)
    def count(slots,upper,left):
        if slots==0:
            return int(left==0)
        if left<0 or left>slots*row_sizes[upper]:
            return 0
        return sum(count(slots-1,i,left-row_sizes[i]) for i in allowed[upper]
                   if row_sizes[i]<=left)

    def generate(slots,upper,left,prefix):
        if not slots:
            yield prefix
            return
        for i in allowed[upper]:
            if count(slots-1,i,left-row_sizes[i]):
                yield from generate(slots-1,i,left-row_sizes[i],prefix+rows[i])

    top=rows.index((q,)*q)
    return count(q,top,size),generate(q,top,size,())


def prepare(q=5):
    n=q**3
    size=q*q
    number,heights=bounded_heights(q,size)
    assert number == 82430
    reference,_,_=profile(q,tuple(q if i<q else 0 for i in range(q*q)))
    pairs=tuple(product(range(q),repeat=2))
    shapes=set()
    max_edges=0
    seen=0
    for h in heights:
        seen+=1
        if h>tuple(h[q*j+i] for i,j in pairs):
            continue
        sh,edges,slab=profile(q,h)
        assert (sh==reference)==slab
        shapes.add(sh)
        if not slab:
            max_edges=max(max_edges,edges)
    assert seen==number
    lower=quadratic_numerator(q,reference)-max(quadratic_numerator(q,s) for s in shapes if s!=reference)
    assert len(shapes) == 13891 and max_edges == 186
    assert Fraction(lower, n*n*size) == Fraction(44, 625)
    assert Fraction(quadratic_numerator(q,reference), n*n*size) == Fraction(4, 5)
    print(f'{number:,} balanced downsets and {len(shapes):,} profiles. Endpoints checked.', flush=True)
    return shapes,reference


Q=5
N=Q**3
SIZE=Q*Q

def verify():
    high,low=7,40
    delta=Fraction(44,625)
    end=Fraction(1,1<<high)
    alpha_end=Fraction(1,1<<low)
    assert delta-Fraction(28,5)*end-delta*end**2*(1+4*end)>0
    assert Fraction(57,50)*(1-alpha_end)**2 >= Fraction(1139,1000)
    profiles,reference=prepare(Q)
    pairs,compiled=prepare_differences(Q,{SIZE:sorted(profiles)},reference)
    terms={term for term,_ in pairs}
    p=ratio(SIZE,N)
    prior,log_prior={SIZE:p},{SIZE:log_range(p)}
    pending=[(SCALE>>high,SCALE-(SCALE>>low),0)]
    accepted=[]
    while pending:
        lo,hi,depth=pending.pop()
        center=(lo+hi)//2
        radius=max(center-lo,hi-center)
        values={term:value_and_derivative(Q,term,(lo,hi),center,prior,log_prior)
                for term in terms}
        components=signed_lower_components(values,pairs)
        bound=compiled_lower_bounds(components,pairs,radius,compiled)[SIZE]
        if bound>0:
            accepted.append((depth,bound))
        else:
            assert depth<BITS-1 and lo<center<hi
            pending.extend(((lo,center,depth+1),(center,hi,depth+1)))
    print(f'{len(accepted)} intervals at depth {max(d for d,_ in accepted)}. '
          f'Gap at least {Fraction(min(b for _,b in accepted),SIZE*N*SCALE)} nats.', flush=True)

if __name__=='__main__':
    verify()
