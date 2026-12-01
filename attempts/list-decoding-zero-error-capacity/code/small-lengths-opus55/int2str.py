"""Convert tsearch output 'n=.. M=..: ints' to words (coordinate i = i-th base-3 digit, least significant first)."""
import sys
line = open(sys.argv[1]).read().split(':')
n = int(line[0].split()[0][2:])
for w in map(int, line[1].split()):
    print("".join(str((w // 3**i) % 3) for i in range(n)))
