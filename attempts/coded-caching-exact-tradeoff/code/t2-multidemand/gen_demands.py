import random, sys
random.seed(int(sys.argv[1])); n=int(sys.argv[2])
out=set()
while len(out)<n:
    d=[random.randrange(6) for _ in range(6)]
    if len(set(d))>=4: out.add(''.join(str(x+1) for x in d))
print(','.join(sorted(out)))
