# What a second copy buys

How much sharper can incompatible qubit observables be measured together when two identical copies are available?

## What is known

Sources marked * were opened on 31 December 2026: arXiv:2602.22792 was read in large part, the other three were searched for the
statements given here and not read through. The rest are cited from what these papers and search results say of them.

- Two and three orthogonal directions on one copy: sharpness \(1/\sqrt2\) and \(1/\sqrt3\) (Busch 1986; Yu and Oh 2013).
- Coplanar directions on one copy: decided by the perimeter of the hull of the Bloch vectors (Yoshino et al., arXiv:2609.38836, preprint).
- * Carmeli et al., arXiv:1605.07551: the multi-copy setting, a structure theorem for joint observables on several copies, and
  three orthogonal qubit observables on two copies, with \(\sqrt3/2\).
- * Patra et al., arXiv:2504.04723: antiparallel pairs measure three orthogonal components exactly.
- * Agarwal et al., arXiv:2602.22792: \(2\sqrt2/3\) for three directions at \(60^\circ\) on two copies; \(N\) observables are never exact on \(N-1\)
  copies; for coplanar sets parallel and antiparallel pairs agree. They state the belief, from numerical evidence, that the
  single-copy order of two sets persists on \(k\) identical copies, and ask for a proof or a counterexample.
- * Tendick et al., arXiv:2506.21223: a lower bound \(\frac{n(d+m)}{m(d+n)}\) for any \(m\) measurements on \(n\) copies, from cloning.

Not found in print: a general bound on the gain, the values for all directions on two copies, a counterexample to that belief.

## Framework

The symmetric part of \(\rho\otimes\rho\) is a single spin 1 and the singlet imposes nothing. A joint measurement on two copies is a set of
positive operators on spin 1 whose signed sums are \(\eta\,v\cdot J\). On one copy the same problem has a dual: vectors \(y_v\) with
\(\sum_v v\cdot y_v=1\), and \(\eta_1\) is the least possible value of \(\max|\sum_v\pm y_v|\). The same vectors, contracted with \(J\), bound \(\eta_2\). What limits the
gain is the quadrupole: polarised states of spin 1 carry one, and in a measurement they must cancel.

## Method

Bound \(\eta_2\) by \(\eta_1\) through the dual; find when the bound is met; use the gap between the planar and the spatial factor to look for a
reversal of order. First test: semidefinite programs for about thirty random sets of two to four directions. Every ratio
\(\eta_2/\eta_1\) lay between \(1\) and \(3/2\), and below \(\sqrt2\) for coplanar sets.

## Done when

Sharp general bounds on the gain with proofs, exact values for the symmetric sets, and a check in exact arithmetic of any
example that decides a published question.
