"""Exact integer profile sums with outward rounding and vectorized accumulation."""
from array import array
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from time import perf_counter

import numpy as np

from verify_eight_symbols import partition_minimum
from verify_fibers import value_and_derivative
from verify_ternary import BITS, SCALE, log_range, ratio


def enumerate_profiles(q):
    """Store each profile as a compact count vector indexed by (degree, membership)."""
    n = q*q
    assert n<256
    width = 4*q+2
    profiles = defaultdict(set)
    max_internal_edges = 0
    for rows in combinations_with_replacement(range(q+1),q):
        size = sum(rows)
        if not size:
            continue
        cols = tuple(q-bisect_right(rows,j) for j in range(q))
        # The transpose has the same labeled histogram.
        if rows > tuple(reversed(cols)):
            continue
        histogram = [0]*width
        for r in rows:
            for j,c in enumerate(cols):
                histogram[2*(r+c)+int(j<r)] += 1
        profiles[size].add(bytes(histogram))
        if size==q and q not in rows and q not in cols:
            max_internal_edges=max(max_internal_edges,sum(d*(d-1) for d in rows+cols))
    return profiles, max_internal_edges


def compile_profiles(q, profiles):
    """Compile the signed profile counts and check the endpoint coefficients."""
    n=q*q
    line = bytearray(4*q+2)
    line[2] = n-q
    line[2*(q+1)+1] = q
    assert bytes(line) in profiles[q]
    components, groups = [], {}
    indices={}
    entries=array('I')
    starts=array('I')
    max_length=0
    quadratic={}
    nonline=None
    for k, group in sorted(profiles.items()):
        start=len(starts)
        quadratic_factors = [(q*(d//2)-2*k)**2 for d in range(len(line))]
        largest=-1
        for shape in group:
            nz=tuple((i,c) for i,c in enumerate(shape) if c)
            quad=sum(quadratic_factors[i]*c for i,c in nz)
            largest=max(largest,quad)
            if k==q and shape==line:
                continue
            if k==q:
                nonline=quad if nonline is None else max(nonline,quad)
            signed = {(q,d//2,d%2):k*c for d,c in enumerate(line) if c}
            for d,c in nz:
                key=(k,d//2,d%2)
                signed[key]=signed.get(key,0)-q*c
            starts.append(len(entries))
            for key,mult in signed.items():
                if mult:
                    item=(key,mult)
                    if item not in indices:
                        indices[item]=len(components)
                        components.append(item)
                    entries.append(indices[item])
            max_length=max(max_length,len(entries)-starts[-1])
        groups[k] = slice(start,len(starts))
        quadratic[k]=Fraction(largest,n*n*k)
    upper = Fraction(q-1,q)
    return (components,groups,np.asarray(entries),np.asarray(starts),max_length,
            upper-Fraction(nonline,n*n*q),
            q*upper+partition_minimum(q,{k:-v for k,v in quadratic.items()}))


def interval_minimum(components, terms, radius, groups, entries, starts, max_length):
    left,right=[],[]
    for term,count in components:
        val,der=terms[term]
        if count<0:
            val,der=val[::-1],der[::-1]
        left.append(count*(val[0]*SCALE+radius*der[0]))
        right.append(count*(val[0]*SCALE-radius*der[1]))
    largest=max(max(abs(v) for v in left),max(abs(v) for v in right))
    shift=max(0,largest.bit_length()+max_length.bit_length()-62)
    l=np.array([x>>shift for x in left],dtype=np.int64)
    r=np.array([x>>shift for x in right],dtype=np.int64)
    sums=np.minimum(np.add.reduceat(l[entries],starts),np.add.reduceat(r[entries],starts))
    return {k:(int(sums[group].min())<<shift)//SCALE for k,group in groups.items()}


def verify(q,high,low):
    n=q*q
    now=perf_counter()
    profiles, edges = enumerate_profiles(q)
    count=sum(map(len,profiles.values()))
    components,groups,entries,starts,max_length,gap_bal,gap_unbal=compile_profiles(q, profiles)
    del profiles
    assert (gap_bal, gap_unbal) == (Fraction(5, 36), Fraction(11, 78))
    assert edges == 112 and count == 1354125
    print(f'{count:,} distinct profiles. Endpoints verified in {perf_counter()-now:.1f}s.', flush=True)
    prior={k:ratio(k,n) for k in groups}
    log_prior={k:log_range(p) for k,p in prior.items()}
    keys={term for term,count in components}
    pending=[(SCALE>>high,SCALE-(SCALE>>low),0)]
    accepted=[]
    checked=0
    while pending:
        a,b,depth=pending.pop()
        center=(a+b)//2
        radius=max(center-a,b-center)
        terms={term:value_and_derivative(q,term,(a,b),center,prior,log_prior) for term in keys}
        minimum=interval_minimum(components,terms,radius,groups,entries,starts,max_length)
        nonline=minimum[q]
        minimum[q]=min(0,nonline)
        lower=min(nonline,partition_minimum(q,minimum))
        checked+=1
        if checked%50==0:
            print(f'{checked} nodes, {len(accepted)} accepted, {perf_counter()-now:.1f}s',flush=True)
        if lower>0:
            accepted.append((depth,lower))
            continue
        assert depth<BITS-1 and a<center<b
        pending.extend(((a,center,depth+1),(center,b,depth+1)))
    print(q,len(accepted),max(d for d,b in accepted),Fraction(min(b for d,b in accepted),q*n*SCALE),
          f'completed in {perf_counter()-now:.1f}s',flush=True)


if __name__=='__main__':
    verify(q=12, high=21, low=44)
