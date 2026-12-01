"""Write the codewords of the F2-additive code with columns (h_i,k_i):
word(u)_i = <u,h_i> + 2<u,k_i>  (inner products over F2), u in F2^m.
Usage: python3 gen_additive.py m "h1,k1 h2,k2 ..." > code.txt"""
import sys
m=int(sys.argv[1]); cols=[tuple(map(int,c.split(','))) for c in sys.argv[2].split()]
par=lambda x: bin(x).count('1')&1
words=[''.join(str(par(u&h)+2*par(u&k)) for h,k in cols) for u in range(2**m)]
assert len(set(words))==len(words), "columns not injective"
print('# F2-additive code, m=%d, columns %s'%(m,sys.argv[2]))
for w in words: print(w)
