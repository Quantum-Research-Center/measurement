"""The parents behind the exact values, integrated numerically: all directions, the circle, four copies. NumPy."""
import numpy as np


def spin(j):
    m = np.arange(j, -j - 1, -1)
    up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1)
    return (up + up.T) / 2, (up - up.T) / 2j, np.diag(m)


def coherent_marginal(j, f, n=200):
    """(2j+1) times the average over the sphere of f(z.m) |m><m|, whose off-diagonal part vanishes; Gauss points on each piece."""
    k = np.arange(int(2 * j) + 1)
    binom = np.array([np.prod([(2 * j - i) / (i + 1) for i in range(q)]) for q in k])
    x, w = np.polynomial.legendre.leggauss(n)
    out = np.zeros(len(k))
    for a, b, value in f:
        t, u = (b - a) / 2 * x + (a + b) / 2, (b - a) / 2 * w
        p = binom[:, None] * ((1 + t) / 2) ** (2 * j - k)[:, None] * ((1 - t) / 2) ** k[:, None]
        out += value * (2 * j + 1) / 2 * (p * u).sum(1)
    return out


sign = [(-1, 0, -1), (0, 1, 1)]
for N, eta in ((1, 1 / 2), (2, 3 / 4)):                       # all directions, Theorem 3
    assert np.allclose(coherent_marginal(N / 2, sign), eta * 2 / N * np.diag(spin(N / 2)[2]))

s = np.sqrt((6 - np.sqrt(26)) / 10)                           # four copies, Proposition 5
f = [(-1, -s, -1), (-s, 0, 1), (0, s, -1), (s, 1, 1)]
eta4 = (np.sqrt(26) - 1) / 5
assert np.allclose(coherent_marginal(2, f), eta4 / 2 * np.arange(2, -3, -1))
assert eta4 / 2 <= 3 / 4                                      # the spin-1 block

L = spin(1)                                                   # the circle, Theorem 3
phi = (np.arange(4000) + .5) * 2 * np.pi / 4000
psi = np.stack([np.exp(-1j * phi), np.ones_like(phi), np.exp(1j * phi)]) / np.sqrt(3)
total = 3 * np.einsum('ap,bp->ab', psi, psi.conj()) / len(phi)
assert np.allclose(total, np.eye(3))
for a in np.linspace(0, np.pi, 7):
    mark = np.sign(np.cos(phi - a))
    got = 3 * np.einsum('p,ap,bp->ab', mark, psi, psi.conj()) / len(phi)
    assert np.allclose(got, 2 * np.sqrt(2) / np.pi * (np.cos(a) * L[0] + np.sin(a) * L[1]), atol=2e-3)

rng = np.random.default_rng(1)                                # Lemma 2: positivity of R + j.L
cart = [np.array([[0, 0, 0], [0, 0, -1j], [0, 1j, 0]]), np.array([[0, 0, 1j], [0, 0, 0], [-1j, 0, 0]]), np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 0]])]
for _ in range(4000):
    m = rng.normal(size=(3, 3)); R = m @ m.T; v = rng.normal(size=3) * rng.uniform(0, 2)
    low = np.linalg.eigvalsh(R + sum(a * b for a, b in zip(v, cart)))[0]
    if abs(low) > 1e-9:
        assert (low > 0) == (v @ R @ v < np.linalg.det(R))
print("all directions 1/2, 3/4; circle", 2 * np.sqrt(2) / np.pi, "; four copies", eta4)
