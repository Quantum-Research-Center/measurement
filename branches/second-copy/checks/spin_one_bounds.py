"""The two inequalities behind Theorem 2, on random spin-1 measurements. NumPy.

Random measurements are drawn, and the bounds |<J>| <= 1 and, in a plane, the averaged bound
2 sqrt(2)/3 used in the proof are tested, with the operator inequality behind the second."""
import numpy as np
rng = np.random.default_rng(0)
r = 1 / np.sqrt(2)
Jx, Jy, Jz = np.array([[0, r, 0], [r, 0, r], [0, r, 0]]), np.array([[0, -1j * r, 0], [1j * r, 0, -1j * r], [0, 1j * r, 0]]), np.diag([1., 0, -1])
P0 = np.diag([0., 1, 0])
for a in np.linspace(0, 2 * np.pi, 13):                       # J_u <= (1 + P0)/sqrt2, tight
    low = np.linalg.eigvalsh((np.eye(3) + P0) / np.sqrt(2) - np.cos(a) * Jx - np.sin(a) * Jy)
    assert abs(low[0]) < 1e-12
for _ in range(500):
    k = rng.integers(3, 9)
    A = rng.normal(size=(k, 3, 3)) + 1j * rng.normal(size=(k, 3, 3))
    A[:, :, 1:] *= rng.uniform(0, .3)                         # nearly pure elements come closest to the bound
    G = A @ A.conj().transpose(0, 2, 1)
    val, vec = np.linalg.eigh(G.sum(0))
    T = vec @ np.diag(val ** -.5) @ vec.conj().T
    G = T @ G @ T
    j = np.array([[np.trace(g @ J).real for J in (Jx, Jy, Jz)] for g in G])
    t = np.trace(G, axis1=1, axis2=2).real
    assert np.all(np.linalg.norm(j, axis=1) <= t + 1e-12)
    assert np.linalg.norm(j[:, :2], axis=1).sum() / 3 <= 2 * np.sqrt(2) / 3 + 1e-12
print("ok")
