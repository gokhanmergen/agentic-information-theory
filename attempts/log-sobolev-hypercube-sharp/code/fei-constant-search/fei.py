import numpy as np
def wht(v):
    v=np.array(v,dtype=np.int64).copy(); n=v.size; h=1
    while h<n:
        v=v.reshape(-1,2,h); a=v[:,0,:].copy(); b=v[:,1,:].copy()
        v[:,0,:]=a+b; v[:,1,:]=a-b; v=v.reshape(n); h*=2
    return v
def stats(f):  # f: array of +-1, length 2^n ; returns H (bits), I, mean
    N=f.size; n=N.bit_length()-1
    c=wht(f)  # integer, = 2^n fhat
    p=(c.astype(np.float64)/N)**2
    pc=np.array([bin(i).count('1') for i in range(N)])
    nz=p>0
    H=-(p[nz]*np.log2(p[nz])).sum(); I=(p*pc).sum()
    return H,I,c[0]/N
def from_hex(s,n):
    b=int(s,16); bits=np.array([(b>>i)&1 for i in range(2**n)])
    return 1-2*bits
