#!/usr/bin/env python3
"""Sanity check (not part of any proof) of the small-common-summand expansion, d = 2:
X ~ N(0,A), Y ~ N(0,B) non-proportional, W = eps*W0 with W0 a fixed non-Gaussian
2D Gaussian mixture. Predicted: gap/eps^2 -> (ab/d) Tr((A^-1+B^-1) S0) - g N(W0),
a = det(A)^{1/2}, b = det(B)^{1/2}, g = det(A+B)^{1/2}, S0 = Cov(W0).
Run: python3 check_small_common_summand.py"""
import numpy as np
import sepi_gaussian_outer_2d_search as m

m.NG = 1400
c = 2 * np.pi * np.e
A = np.array([[3.0, 0.0], [0.0, 0.3]])
th = 0.6
R = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
B = R @ np.diag([0.2, 2.5]) @ R.T
w = np.array([0.5, 0.3, 0.2])
mu0 = np.array([[1.0, 0.0], [-1.0, 0.5], [0.2, -1.5]])
S = [np.diag([0.02, 0.05]), np.diag([0.04, 0.01]), np.array([[0.03, 0.01], [0.01, 0.03]])]
mean = w @ mu0
S0 = sum(wk * (Sk + np.outer(mk - mean, mk - mean)) for wk, mk, Sk in zip(w, mu0, S))
hW0 = m.ent_gm2(w, mu0, S)[0]
NW0 = np.exp(hW0) / c
a, b, g = np.sqrt(np.linalg.det(A)), np.sqrt(np.linalg.det(B)), np.sqrt(np.linalg.det(A + B))
pred = a * b / 2 * np.trace((np.linalg.inv(A) + np.linalg.inv(B)) @ S0) - g * NW0
print(f"N(W0) = {NW0:.6f}, det(S0)^(1/2) = {np.sqrt(np.linalg.det(S0)):.6f}")
print(f"predicted limit of gap/eps^2 = {pred:.6f}  (lower bound g*(det S0^(1/2) - N(W0)) = "
      f"{g*(np.sqrt(np.linalg.det(S0))-NW0):.6f})")
for eps in [0.5, 0.25, 0.1, 0.05]:
    mu, Se = eps * mu0, [eps ** 2 * s for s in S]
    N = lambda Sh: np.exp(m.ent_gm2(w, mu, Sh)[0]) / c
    gap = N([s + A for s in Se]) * N([s + B for s in Se]) - N([s + A + B for s in Se]) * N(Se) - a * b
    print(f"eps={eps:5.2f}  gap={gap:+.6e}  gap/eps^2={gap/eps**2:.6f}")
