"""Refinement of tin_lambda_window.py on lam in [1.80, 2.00]: smallest lam (grid step 0.01) where 2- or 3-letter TIN
strictly beats one-letter TIN (by more than 1e-7).  Same channel and optimizers; s_3 with 24 multistarts."""
import numpy as np
import tin_lambda_window as T
for lam in np.arange(1.80, 2.001, 0.01):
    a = T.s1(lam); b = T.s_k(2, lam, T.W2, starts=16); c = T.s_k(3, lam, T.W3, starts=24)
    print(f"{lam:5.2f} s1={a:.7f} s2-s1={b - a:+.2e} s3-s1={c - a:+.2e}", flush=True)
