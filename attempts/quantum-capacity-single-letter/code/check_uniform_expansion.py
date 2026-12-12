"""Finite numerical stress tests for the Dec 11 expansion. No optimization or proof."""
from fractions import Fraction
import numpy as np


def entropy(a):
    v = np.linalg.eigvalsh(a)
    assert v.min() >= -2e-12
    v = v[v > 0]
    return -v @ np.log(v)


def trial(k, s, spread, rng):
    n = 2**k
    distance = np.array([i.bit_count() for i in range(n)])[np.bitwise_xor.outer(range(n), range(n))]
    kernel = s**distance
    # An arbitrary Gram matrix tests the uniform analytic part independently of the flip law.
    d = np.exp(rng.uniform(-spread, 0, n))
    d /= sum(d)
    vectors = rng.normal(size=(n, 3)) + 1j*rng.normal(size=(n, 3))
    vectors /= np.linalg.norm(vectors, axis=1)[:,None]
    corr = vectors @ vectors.conj().T
    a = kernel*np.sqrt(np.outer(d, d))
    b = a*corr
    ij = np.triu_indices(n, k=1)
    x, y = d[ij[0]], d[ij[1]]
    w = np.minimum(x,y)
    t = np.abs(np.log(x)-np.log(y))
    distinct = t>0
    w[distinct] *= t[distinct]/(-np.expm1(-t[distinct]))
    quad = np.sum(kernel[ij]**2*w*(1-np.abs(corr[ij])**2))
    j = kernel - np.eye(n)
    j3 = j @ j @ j
    j4 = j3 @ j
    # Check the much tighter pre-estimate before replacing by 10^6 z^2.
    upper = (2*j3[0,0]/3 + (j4[0,0]+(j4@kernel)[0,0]/(1-s*s)**k)/4)
    assert entropy(b)-entropy(a)-quad <= upper+1e-12
    for r in (1e-15, 1e-6, 0.1):
        tmat = np.diag(np.sqrt(d/(d+r)))
        z = tmat @ j @ tmat
        actual = np.trace(np.linalg.matrix_power(z,4) @ np.linalg.inv(np.eye(n)+z))
        smooth = np.diag(d/(d+r))
        rhs = np.trace(j@smooth@j@smooth@j@smooth@j@kernel)/(1-s*s)**k
        assert actual <= rhs+1e-10


if __name__ == '__main__':
    q = Fraction(1,81920)
    theta = q/2
    assert theta*(1-theta)-q*(1-q)/2 == q*q/4
    rng = np.random.default_rng(20261211)
    count = 0
    for k in range(1,7):
        for s in (0.002,0.05,0.25):
            for spread in (0,10,60,300):
                for _ in range(4):
                    trial(k,s,spread,rng)
                    count += 1
    print('pinching counterexample verified, expansion checks:',count)
