"""Round a logit vector (from the optimisers) to a rational policy num/den and write JSON.
Usage: export_policy.py logits.npy n den out.json"""
import numpy as np, json, sys
from derived_channel_opt import offsets, val_grad
z=np.load(sys.argv[1]); n=int(sys.argv[2]); den=int(sys.argv[3]); out=sys.argv[4]
p=1/(1+np.exp(-np.clip(z,-700,700)))
num=[int(round(v*den)) for v in p]
assert len(num)==offsets(n)[-1]
q=np.array(num)/den
print('float rate of rounded policy', val_grad(n,q,q,want_grad=False))
json.dump({"n":n,"den":den,"num":num},open(out,'w'))
