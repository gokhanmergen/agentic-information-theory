"""Reconstruct the Polak--Schrijver 367-word independent set in C7^{x5} and emit it."""
import itertools, sys
def nbhd(w):
    for d in itertools.product((0,1,-1), repeat=5):
        yield tuple((a+b)%7 for a,b in zip(w,d))
shift=(40,123,40,123,40)
mapped={tuple(((t*pow(7,j,382)+shift[j])%382)*2//109 for j in range(5)) for t in range(382)}
M={v for v in mapped if all(u==v or u not in mapped for u in nbhd(v))}
assert len(M)==327
I_TEXT="""00521 01005 02533 03565 04052 04365 04624 04660 05046 05225
10534 14246 15435 22524 24615 24651 32046 34035 34043 36525
40040 41246 42530 43514 45641 50531 51456 52400 52563 53050
53142 53320 53412 56340 61505 62425 64154 64340 65105 66025"""
I={tuple(map(int,s)) for s in I_TEXT.split()}
R=sorted(M|I); assert len(R)==367
S=set(R)
for i,v in enumerate(R):
    nb=set(nbhd(v))
    assert all(u not in nb for u in R[i+1:])
print("ok", len(R), file=sys.stderr)
print(",\n".join("  [" + ", ".join(map(str,w)) + "]" for w in R))
