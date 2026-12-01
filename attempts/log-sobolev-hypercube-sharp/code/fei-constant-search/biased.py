import numpy as np, itertools
def biased_stats(g, m, mu):
    """g: array of +-1 of length 2^m indexed by x (bit i set => input i = -1).
    mu: mean of each input (in +-1 convention). Returns (Hg, a, mean) where
    Hg = entropy of mu-biased spectrum (incl. empty set), a = sum |S| ghat_mu(S)^2."""
    N=1<<m; p=(1-mu)/2  # Pr[input=-1]
    s=np.sqrt(1-mu*mu)
    # phi(+1)=(1-mu)/s, phi(-1)=(-1-mu)/s ; weights: Pr(+1)=1-p, Pr(-1)=p
    # biased transform via tensor: coefficient S: E[g prod_{i in S} phi(x_i)]
    v=g.astype(float).reshape([2]*m)  # axis order: last axis = bit0
    for ax in range(m):
        v=np.moveaxis(v,ax,0)
        a0,a1=v[0].copy(),v[1].copy()  # a0: x_i=+1 (bit 0), a1: x_i=-1
        v[0]=(1-p)*a0+p*a1
        v[1]=(1-p)*a0*(1-mu)/s + p*a1*(-1-mu)/s
        v=np.moveaxis(v,0,ax)
    c=v.reshape(N)
    w=c*c
    sizes=np.array([bin(i).count('1') for i in range(N)])
    nz=w>1e-300
    Hg=-(w[nz]*np.log2(w[nz])).sum()
    return Hg,(w*sizes).sum(),c[0]
def tower(g,m,mu,H0,I0):
    Hg,a,mean=biased_stats(g,m,mu)
    s2=1-mu*mu; h0=-(mu*mu)*np.log2(mu*mu) if mu!=0 else 0.0
    r=a/s2; d=Hg+a*(np.log2(s2)-h0/s2)
    if r<=1: return None
    return (H0+d/(r-1))/I0, r, d, mean
