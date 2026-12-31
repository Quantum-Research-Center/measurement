"""The counterexample of the paper (Theorem 4), in rational arithmetic only. Standard library.

A = three coplanar directions at 60 degrees;  B = {x, y, n}, n = (8,8,3)/sqrt(137).
Shown here:  eta_1(B) < 2/3  and  eta_2(B) >= 0.9433.
Known by proof:  eta_1(A) = 2/3  and  eta_2(A) = 2 sqrt(2)/3 < 0.94281.
"""
import json
from fractions import Fraction as F
from pathlib import Path

d = json.loads((Path(__file__).parent / "counterexample.json").read_text())
eta = F(d["eta"])
w = [F(x) for x in d["direction"]]
norm2 = sum(x * x for x in w)
S = ((1, 1, 1, -1), (1, 1, -1, 1), (1, -1, 1, 1))   # sign of direction v in outcome class k; the other four classes are antipodal
dot = lambda a, b: sum(x * y for x, y in zip(a, b))

# 1. Upper bound on eta_1(B): vectors y_v with sum v.y_v = c give eta_1 <= max_k |sum_v s_vk y_v| / c.
y = [[F(x) for x in v] for v in d["y"]]
r_low = F(117046, 10000)                    # a rational below sqrt(137)
assert r_low ** 2 < norm2
assert dot(w, y[2]) > 0
c = y[0][0] + y[1][1] + dot(w, y[2]) / F(117047, 10000)   # a lower bound on sum v.y_v
assert F(117047, 10000) ** 2 > norm2
largest = max(dot(z, z) for z in ([sum(S[v][k] * y[v][a] for v in range(3)) for a in range(3)] for k in range(4)))
assert largest < (F(2, 3) * c) ** 2
print("eta_1(B)^2 <=", float(largest / c ** 2), "< 4/9")

# 2. A two-copy parent for B with sharpness eta: G_k = R_k + j_k.L on spin 1, G >= 0 iff R > 0 and j^T R j <= det R.
R = [[[F(x) for x in row] for row in m] for m in d["R"]]
R.append([[F(a == b, 2) - sum(m[a][b] for m in R) for b in range(3)] for a in range(3)])
targets = [[eta, 0, 0], [0, eta, 0], [eta * x / r_low for x in w]]   # the third is a little sharper than needed
j0 = [F(x) for x in d["j0"]]
half = [[F(t) / 2 for t in v] for v in targets]
# solve sum_k s_vk j_k = half_v for j_1, j_2, j_3 given j_0
rest = [[half[v][a] - j0[a] for a in range(3)] for v in range(3)]
total = [sum(rest[v][a] for v in range(3)) for a in range(3)]        # = j_1 + j_2 + j_3
j = [j0] + [[(total[a] - rest[v][a]) / 2 for a in range(3)] for v in (2, 1, 0)]


def det(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))


for v in range(3):
    assert [2 * sum(S[v][k] * j[k][a] for k in range(4)) for a in range(3)] == [F(t) for t in targets[v]]
for k in range(4):
    m = R[k]
    assert all(m[a][b] == m[b][a] for a in range(3) for b in range(3))
    assert m[0][0] > 0 and m[0][0] * m[1][1] - m[0][1] ** 2 > 0 and det(m) > 0
    assert dot(j[k], [dot(row, j[k]) for row in m]) <= det(m)
assert all(2 * sum(R[k][a][b] for k in range(4)) == (a == b) for a in range(3) for b in range(3))
assert (3 * eta) ** 2 > 8                   # eta > 2 sqrt(2)/3
print("eta_2(B) >=", float(eta), "> 2 sqrt(2)/3 =", 8 ** .5 / 3)
