#!/bin/zsh
# usage: exstat.sh n r  -> prints: n r #codes(no zero coord) #coords #badcoords maxbad_per_code
S=${0:A:h}
python3 $S/exhaust.py $1 $2 | $S/normbfs | awk -v n=$1 -v r=$2 '
{ tag=$1; if ($3=="unreachable") {zero[tag]=1; next}
  split($3,a,"="); split($4,b,"="); seen[tag]=1; if (b[2]-2*a[2]>=2) bad[tag]++ }
END { nc=0; nb=0; mx=0; for (t in seen) if (!(t in zero)) { nc++; nb+=bad[t]; if (bad[t]>mx) mx=bad[t] }
      print n, r, nc, nc*n, nb, mx }'
