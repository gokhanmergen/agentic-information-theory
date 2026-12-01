import random, subprocess, itertools
lines=set()
for h in range(1,32):
    for k in range(1,32):
        if h!=k: lines.add(frozenset((h,k,h^k)))
lines=[tuple(sorted(l)) for l in lines]
print(len(lines),'lines in PG(4,2)')
res={}
for trial in range(4000):
    random.seed(trial); L=lines[:]; random.shuffle(L); chosen=[]; used=set()
    for l in L:
        if not used & set(l): chosen.append(l); used|=set(l)
    if len(chosen)==9:
        key=tuple(sorted(chosen))
        res[key]=1
print(len(res),'distinct 9-line partial spreads found')
vals=set()
for key in list(res)[:25]:
    cols=' '.join(f'{l[0]},{l[1]}' for l in key)
    open('sp.txt','w').write(subprocess.run(['python3','gen_additive.py','5',cols],capture_output=True,text=True).stdout)
    out=subprocess.run(['python3','check_pi.py','sp.txt'],capture_output=True,text=True).stdout
    vals.add(out.split('pi=')[1].split()[0])
print(vals)
