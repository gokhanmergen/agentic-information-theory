"""Exact single-edit ambiguity entropy under i.i.d. uniform input (bits), by brute force over x_{-W..W} (W = 9).
For one edit at position 0, enumerate all single edits (k, inserted bits) of the same type that map x to the same output;
under uniform input every such pattern has the same prior probability, so the posterior is uniform and the
ambiguity entropy is E log2 M.  Two models:
  'gallager': x_k -> (B1, B2), both uniform  (Gallager / Tegin-Duman 'Gallager insertion');
  'simple'  : x_k -> (x_k, B), B uniform      (Tegin-Duman 'simple insertion').
To first order in the edit probability a, the uniform-input rate is
  gallager: 1 - h(a) - a + a E log2 M,   i.e. G = -log2 e - 1 + E log2 M;
  simple:   1 - h(a)     + a E log2 M,   i.e. G = -log2 e     + E log2 M,
to be compared with Tegin-Duman (arXiv:2411.14771v4) G2 = -0.5865 and G1 = +0.4901."""
import itertools, math
W = 9; L = 2*W + 1; c = W
def outs(x, k, model):
    if model == 'gallager': return [x[:k] + B + x[k+1:] for B in ('00', '01', '10', '11')]
    return [x[:k+1] + B + x[k+1:] for B in '01']
for model in ('gallager', 'simple'):
    tot = 0.0; n = 0
    for bits in itertools.product('01', repeat=L):
        x = ''.join(bits)
        for y in outs(x, c, model):
            M = sum(outs(x, k, model).count(y) for k in range(1, L-1))
            tot += math.log2(M); n += 1
    E = tot/n
    G = -math.log2(math.e) - (1 if model == 'gallager' else 0) + E
    print(f"{model:9s}: E log2 M = {E:.5f} (window W={W});  uniform-input first-order coefficient G = {G:+.4f}", flush=True)
