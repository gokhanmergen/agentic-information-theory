"""Exact capacity-ratio certificates for quantizers with few output labels."""
from functools import lru_cache
from itertools import combinations_with_replacement


BITS = 128
SCALE = 1 << BITS
TERMS = 44
ZERO = (0, 0)
ONE = (SCALE, SCALE)
if not __debug__:
    raise RuntimeError('Run the verifier with assertions enabled.')


def ratio(a, b):
    assert b > 0
    return a * SCALE // b, -(-a * SCALE // b)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def mul(x, y):
    terms = tuple(a * b for a in x for b in y)
    return min(terms) // SCALE, -(-max(terms) // SCALE)


def scale(x, factor):
    a, b = x[0] * factor, x[1] * factor
    return min(a, b), max(a, b)


def divide(x, denominator):
    assert denominator > 0
    return x[0] // denominator, -(-x[1] // denominator)


def logarithm_series(w):
    """Enclose 2 atanh(w), for exact 0 <= w <= 1/3."""
    lower, upper = w
    assert 0 <= lower <= upper
    mask = SCALE - 1
    square_lower = (lower * lower) >> BITS
    square_upper = (upper * upper + mask) >> BITS
    total_lower = total_upper = 0
    for j in range(TERMS):
        denominator = 2 * j + 1
        total_lower += lower // denominator
        total_upper += (upper + denominator - 1) // denominator
        # Products of nonnegative intervals attain their bounds at matching endpoints.
        lower = (lower * square_lower) >> BITS
        upper = (upper * square_upper + mask) >> BITS
    # The omitted positive tail is bounded by one unit in the last place.
    return 2 * total_lower, 2 * total_upper + 1


# For 0 <= w <= 1/3, the omitted tail is at most
# 2*(1/3)^(2*TERMS+1) / ((2*TERMS+1)*(1-1/9)).
assert 18 * SCALE <= 8 * (2 * TERMS + 1) * 3 ** (2 * TERMS + 1)
LOG_TWO = logarithm_series(ratio(1, 3))


@lru_cache(maxsize=16000)
def log_point(numerator):
    assert numerator > 0
    shift = numerator.bit_length() - 1
    mantissa_base = 1 << shift
    w = ratio(numerator - mantissa_base, numerator + mantissa_base)
    return add(logarithm_series(w), scale(LOG_TWO, shift - BITS))


def log_range(x):
    return log_point(x[0])[0], log_point(x[1])[1]


def phi(x):
    return add(sub(mul(x,log_range(x)),x),ONE)


def divide_power(box, x, degree):
    factor=SCALE**degree
    denominator=x**degree
    return (box[0]*factor//denominator,-((-box[1]*factor)//denominator))


def verify_capacity_ratio(q, information_limit, retention=(0, SCALE)):
    retention_lo, retention_hi = retention
    assert 0 <= retention_lo < retention_hi <= SCALE
    a=q-1

    @lru_cache(maxsize=300000)
    def g(x):
        """Enclose C_q(x)/x**2, including its continuous endpoint values."""
        if x==0:
            return ratio(a,2)
        if x==SCALE:
            return log_range(scale(ONE,q))
        left=(SCALE+a*x,)*2
        right=(SCALE-x,)*2
        cap=divide(add(phi(left),scale(phi(right),a)),q)
        return divide_power(cap,x,2)

    @lru_cache(maxsize=16000)
    def minimum(lo,hi):
        """Lower bound G on the interval by its support line at the midpoint."""
        mid=(lo+hi)//2
        assert lo<mid<hi
        left=(SCALE+a*mid,)*2
        right=(SCALE-mid,)*2
        cap=divide(add(phi(left),scale(phi(right),a)),q)
        velocity=divide(scale(sub(log_range(left),log_range(right)),a),q)
        derivative=divide_power(sub(mul((mid,mid),velocity),scale(cap,2)),mid,3)
        value=divide_power(cap,mid,2)[0]
        return value + min(mul((lo-mid,hi-mid),derivative)[0],0)

    pending=[(retention_lo,retention_hi,0,SCALE,0)]
    success=[]
    checked=0
    while pending:
        a_l,a_r,b_l,b_r,depth=pending.pop()
        cross_lo=a_l*b_l//SCALE
        cross_hi=-(-(a_r*b_r)//SCALE)
        cross=max(g(cross_lo)[1],g(cross_hi)[1])
        u,v=minimum(a_l,a_r),minimum(b_l,b_r)
        assert u>0 and v>0
        lower=(u*v)//SCALE
        upper=mul(information_limit,(cross,cross))[1]
        gap=lower-upper
        checked+=1
        if gap>0:
            success.append((depth,gap))
        elif a_r-a_l>=b_r-b_l:
            mid=(a_l+a_r)//2
            pending.extend(((a_l,mid,b_l,b_r,depth+1),(mid,a_r,b_l,b_r,depth+1)))
        else:
            mid=(b_l+b_r)//2
            pending.extend(((a_l,a_r,b_l,mid,depth+1),(a_l,a_r,mid,b_r,depth+1)))
        assert depth < 32 and checked < 1_000_000
    return len(success), max(depth for depth, _ in success)


def count_quinary_size_patterns(cutoff=ratio(1393, 1000)):
    total = 125
    terms = {size: scale(log_range(scale(ONE, size)), size)
             for size in range(1, total + 1)}
    log_total = log_range(scale(ONE, total))
    assert log_range(scale(ONE, 4))[1] < cutoff[0]
    patterns = excluded = 0
    for prefix in combinations_with_replacement(range(1, 63), 4):
        last = total - sum(prefix)
        if last < prefix[-1]:
            continue
        patterns += 1
        entropy = sub(log_total, divide((
            sum(terms[size][0] for size in (*prefix, last)),
            sum(terms[size][1] for size in (*prefix, last)),
        ), total))
        if entropy[1] <= cutoff[0]:
            excluded += 1
        else:
            assert entropy[0] > cutoff[1]
    assert patterns == 91606
    return excluded, patterns

def check_analytic_tail(q, m):
    """The analytic criterion then holds at this q and all larger q."""
    log_m = log_range(scale(ONE, m))
    assert phi(scale(ONE, q))[0] > (q - 1) * log_m[1]
    assert (q - 1) * SCALE > 2 * log_m[1]


def check_limitation():
    q, a = 6, 5
    def capacity(x):
        return divide(add(phi((SCALE + a*x,) * 2),
                          scale(phi((SCALE - x,) * 2), a)), q)

    log_five = log_range(scale(ONE, 5))
    assert mul(log_five, capacity(SCALE // 4))[0] > mul(capacity(SCALE // 2), capacity(SCALE // 2))[1]
    print('The capacity-ratio criterion fails for q=6, m=5 at rho=t=1/2.')


if __name__ == '__main__':
    for m, first, analytic_tail in ((3, 4, 6), (4, 5, 9), (5, 7, 11), (6, 8, 14), (7, 9, 16)):
        for q in range(first, analytic_tail):
            print(q, m, *verify_capacity_ratio(q, log_range(scale(ONE, m))), flush=True)
        check_analytic_tail(analytic_tail, m)
    limits = (896, 1176, 1393, 1571, 1721, 1851, 1965, 2068, 2160, 2245)
    for q, numer in enumerate(limits, start=3):
        print(q, f'{numer}/1000 nats', *verify_capacity_ratio(q, ratio(numer, 1000)), flush=True)
    excluded, patterns = count_quinary_size_patterns()
    print(f'Quinary three-coordinate exclusion: {excluded:,} of {patterns:,} five-label patterns.')
    check_limitation()
