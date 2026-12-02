"""NON-LOAD-BEARING heuristic search (PyTorch, Adam on a softmax/sigmoid relaxation of
stochastic feedback encoders) for n-letter strategies maximising
(I(U;Y1^n)+I(V;Y2^n))/n. Usage: python nletter_search.py {bsc|bec} a b n |U| |V| n_seeds
Seeds are 0..n_seeds-1 (torch.manual_seed); 4000 Adam steps, lr 0.05. Reports the best value seen.
"""
import torch, math, sys
torch.set_default_dtype(torch.float64)
def chan(name,a,b):
    # returns W[x, y1, y2] for binary input
    if name=="bsc":
        W=torch.zeros(2,2,2)
        for x in range(2):
            for y1 in range(2):
                for y2 in range(2):
                    W[x,y1,y2]=(a if y1!=x else 1-a)*(b if y2!=x else 1-b)
    if name=="bec":  # outputs 0,1,e(=2)
        W=torch.zeros(2,3,3)
        for x in range(2):
            for e1 in range(2):
                for e2 in range(2):
                    W[x,2 if e1 else x,2 if e2 else x]+=(a if e1 else 1-a)*(b if e2 else 1-b)
    return W
def run(W,n,A,B,seed,iters=4000,lr=0.05):
    torch.manual_seed(seed)
    K1,K2=W.shape[1],W.shape[2]; K=K1*K2
    Wf=W.reshape(2,K)
    lu=torch.randn(A,requires_grad=True); lv=torch.randn(B,requires_grad=True)
    enc=[(3*torch.randn(A,B,K**i)).requires_grad_() for i in range(n)]
    opt=torch.optim.Adam([lu,lv]+enc,lr=lr)
    best=-1
    for it in range(iters):
        pu=torch.softmax(lu,0); pv=torch.softmax(lv,0)
        J=(pu[:,None]*pv[None,:])[:,:,None]
        for i in range(n):
            q=torch.sigmoid(enc[i])
            T=(1-q)[...,None]*Wf[0]+q[...,None]*Wf[1]
            J=(J[...,None]*T).reshape(A,B,-1)
        J=J.reshape([A,B]+[K1,K2]*n)
        y1d=[2+2*i for i in range(n)]; y2d=[3+2*i for i in range(n)]
        P1=J.sum(dim=[1]+y2d).reshape(A,-1); P2=J.sum(dim=[0]+y1d).reshape(B,-1)
        def MI(P):
            P=P.clamp_min(1e-300); a=P.sum(1,keepdim=True); b=P.sum(0,keepdim=True)
            return (P*torch.log2(P/(a*b))).sum()
        val=(MI(P1)+MI(P2))/n
        opt.zero_grad(); (-val).backward(); opt.step()
        best=max(best,val.item())
    return best
if __name__=="__main__":
    name=sys.argv[1]; a,b=float(sys.argv[2]),float(sys.argv[3]); n,A,B,S=map(int,sys.argv[4:8])
    W=chan(name,a,b)
    for s in range(S):
        print(name,a,b,n,A,B,s,"val=%.6f"%run(W,n,A,B,s),flush=True)
