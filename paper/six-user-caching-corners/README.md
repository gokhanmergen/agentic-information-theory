# Exact Rates for Six-User Coded Caching at One-Third Library Memory

**Plain-language summary:** Six users each save a third of a file library before deciding what to request. For libraries of six, eight or nine files, the server must sometimes send at least four thirds of a file, even if the users store mixtures of files. A scheme sending twenty short messages reaches that limit.

This is a draft Note awaiting independent review. See [editorial review](REVIEW.md).

## Supplementary verification

The exact coefficients are in [six files](../../attempts/coded-caching-exact-tradeoff/code/t2-multidemand/certificates/N6K6_t2.json), [eight files](../../attempts/coded-caching-exact-tradeoff/code/t2-multidemand/certificates/N8K6_t2.json), and [nine files](../../attempts/coded-caching-exact-tradeoff/code/t2-multidemand/certificates/N9K6_t2.json). The respective lists `elemental`, `cache`, `rate` and `file_entropy` contain the weights in the appendix. In each elemental row `K` is the conditioning set.

Run these commands from the project root, with Python assertions enabled. Verification of the fractions needs only the standard library.

~~~sh
C=attempts/coded-caching-exact-tradeoff/code
python3 "$C/man-corner-lp/check_certificate.py" "$C"/t2-multidemand/certificates/N*K6_t2.json
cd lean
lake build InfoTheory.PaperProofs.CachingSixCorners
export LEAN_STACK_SIZE_KB=131072
for m in CachingSixAchievable CachingSixConverseSupport.{Replay,Files6,Files8,Files9} CachingSixConverse CachingSixCorners
do
  lake env leanchecker "InfoTheory.PaperProofs.$m" || exit 1
done
~~~

Use Bash or Zsh for brace expansion. The [proof data generator](../../lean/InfoTheory/PaperProofs/CachingSixConverseSupport/generate.py) regenerates the three data modules from the fractions. Lean checks the witnesses independently. [Search details](../../attempts/coded-caching-exact-tradeoff/2026-12-11-codex-three.md) describe how to reproduce the eight- and nine-file searches.
