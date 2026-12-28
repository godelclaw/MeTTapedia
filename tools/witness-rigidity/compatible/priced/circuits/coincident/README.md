# One lookup for both a value and a coefficient

Work over a nontrivial commutative ring of characteristic two. Let V
have v elements. Given an arbitrary table f on subsets of V define

```
E(S,T) = [S ⊆ T] f(S) + [T ⊆ S] f(T) + [S = T = V] f(V).
```

The joint subset sum exchanges the first two summands. For fixed A ⊆ S
the first term contributes f(A) once per B with A ⊆ B ⊆ T. This count
is odd exactly at A = T. The last summand is fixed. So the multilinear
polynomial with squarefree coefficients E has Boolean values E too.
Putting T = V recovers f, including at the top where the two incidence
terms cancel. A request at (S,T) reads f(S ∩ T) if S and T are strictly
comparable or both full. Otherwise it returns zero. Coefficients at
nonsquarefree exponents vanish.

[Coincident Boolean functions](https://www.tandfonline.com/doi/abs/10.1080/00207160.2010.509428)
are the classical fixed points of the subset transform. The point here
is the cost of a section of restriction, and how much formal hardness
this section preserves.

## Shared arithmetic gates

Let p be any circuit realizing f on the cube and lift p the polynomial
just described. If the least functional cost of p is s, that of lift p
lies in [s, s + 30v + 12]. Use the two blocks to form the intersection,
route that through a single copy of the circuit, and multiply by the
mask obtained with the constant table 1. Restricting the second block
to ones proves the reverse inequality. The construction permits arbitrary
fan-out and charges inputs and constants. See `Coincident.lower`,
`additive`, `one_query` and `route`.

More strongly, the same restriction recovers the *formal* multilinear
representative of p. Both sides are multilinear and agree on the cube.
Consequently any s-gate formal circuit for lift p gives one of size
at most s for the multilinearization of p (`project`, `formal_lower`).
This transfers a lower bound even when the circuit for f itself has
arbitrary individual degrees.

## A cycle application

For an m by m directed adjacency matrix S, m positive, let f(S) test
whether the entire set of ones is one directed cycle on all vertices.
Check one incoming and one outgoing edge at every vertex and follow
the unique outgoing edge from a fixed vertex for m steps, checking
the first return. This works with loops and is uniform. Extra edges
are grounds for rejection.

The lift has 2m² variables. Values and squarefree coefficients have
the same polynomial-time test and the same cubic functional circuit
(`cycle_read`, `cycle_upper`). Set T to all ones and take the homogeneous
part of degree m. By [minimum-layer interpolation](../multilinear)
this is exactly the formal directed Hamiltonian cycle polynomial.
Every s-gate formal circuit for the lift therefore gives a shared
circuit of size at most s(m+1)(2m+3) for that polynomial
(`cycle_project`, `cycle_lower`, `separation`).

In particular, any superpolynomial formal lower bound for the cycle
polynomial in characteristic two yields the same qualitative separation
inside the coincident class. The [external circuit statement](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Statement.lean#L18-L41)
is a separate input to that implication. The Lean files prove the finite
reduction independently of it. Compare [Hrubeš, Theorem 1](https://users.math.cas.cz/~hrubes/PDFs/Mult.pdf)
on hardness of multilinearization. The extra constraint here makes even
the coefficient test identical to evaluation.

Over the two-element field this also tests an inference in proof
complexity. Explicit coefficients and a large formal circuit lower
bound can coexist with cheap pointwise evaluation. Neither value
of a nonconstant multilinear polynomial gives a contradiction on the
cube. See [the IPS discussion](../multilinear) for the residual
identity that must be treated formally. The [Santhanam–Tzameret
diagonal argument](https://www.doc.ic.ac.uk/~itzamere/IPS-natProofs.pdf#page=3)
has separate field and tautologicity conditions. The reduction above
gives no IPS or unrestricted Boolean circuit lower bound.

## Checks

From this directory run `python3 -B check.py`. The control computes
subset sums independently on all 278 truth tables through three
variables and 112 further basis vectors through six. It compares cycle
tests with rooted permutations, checks 262,404 pairs of matrices through
order three, and tests both the missing correction and odd characteristic.

From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CoincidentCycles
lake env python3 -B ../../tools/witness-rigidity/replay.py CoincidentAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
