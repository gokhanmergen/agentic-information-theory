"""Time-domain sanity check of the 4-mode code (beta,-beta | i gamma | -i gamma) at P = 1:
run the actual covariance recursion K_{i+1} = L (K_i - K_i 1 1' K_i / (1 + 1'K_i 1)) L^H from the
message-point covariance K_1 = diag(2/3) (uniform on the square [-1,1]^2 per complex mode),
and Monte-Carlo the encoder/decoder (complex form, unit complex noise) to check
(i) per-user powers -> P, (ii) per-mode decoding errors D_n = L^{-n} s_n shrink like |lambda|^{-n}."""
import numpy as np
beta, gamma = 1.165249949491591958, 1.3332403931805477519
lam = np.array([beta, -beta, 1j * gamma, -1j * gamma]); own = np.array([0, 0, 1, 2])
L = np.diag(lam); one = np.ones(4)
K = np.eye(4) * (2 / 3); n = 400; pw = []
for i in range(n):
    E = np.zeros((3, 4)); E[own, np.arange(4)] = 1
    pw.append(np.real(np.diag(E @ K @ E.T)))
    # information form of the same recursion (numerically stable):
    # K_{i+1}^{-1} = L^{-H} (K_i^{-1} + 1 1') L^{-1}
    Li = np.linalg.inv(L)
    K = np.linalg.inv(Li.conj().T @ (np.linalg.inv(K) + np.outer(one, one)) @ Li)
pw = np.array(pw)
print('power at step n (users 1..3):', pw[-1], '  running average:', pw.mean(0))
M = 1 / (np.conj(lam)[:, None] * lam[None, :] - 1); Kst = np.linalg.inv(M)
print('closed-form DARE solution matches recursion:', np.max(np.abs(K - Kst)))
# Monte Carlo of the scheme
rng = np.random.default_rng(0); trials = 2000; n = 60
err = np.zeros((trials, 4))
for t in range(trials):
    theta = rng.uniform(-1, 1, 4) + 1j * rng.uniform(-1, 1, 4)
    s = theta.copy(); Kc = np.eye(4) * (2 / 3); est = np.zeros(4, complex)
    for i in range(n):
        y = s.sum() + (rng.normal() + 1j * rng.normal()) / np.sqrt(2)
        g = Kc @ one / (1 + np.real(one @ Kc @ one))
        shat = g * y                                  # LMMSE of s_i from Y_i (s_i is zero-mean given the past)
        est += np.linalg.matrix_power(L, -i) @ shat   # decoder accumulates  sum_i L^{-i} shat_i  (s_1 = theta)
        s = L @ (s - shat)
        Kc = L @ (Kc - np.outer(g, one @ Kc)) @ L.conj().T
    err[t] = np.abs(theta - est) ** 2
print('n =', n, ' mean |theta - est|^2 per mode :', err.mean(0))
print('predicted |lambda|^{-2n} * K*_pp          :', np.abs(lam) ** (-2 * n) * np.real(np.diag(Kst)))  # theta - est = L^{-n} s_{n+1}
