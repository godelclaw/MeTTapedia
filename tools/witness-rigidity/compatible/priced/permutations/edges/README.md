# How many transitions does a minimum branching program need?

Suppose a homogeneous layered algebraic branching program over a field reads $n$ letters from an alphabet of size $n$. Its coefficient on a word is nonzero exactly when that word is a permutation. There are at least $2^n$ vertices, counting both ends. **If there are exactly that many vertices, every vertex at depth $k<n$ needs at least $n-k$ outgoing edges.** In particular it takes at least $n2^{n-1}$ edges. A transition may read an arbitrary linear form. All histories can share the next layer.

The statement covers arbitrary nonzero weights on permutations whenever the vertex bound is attained. For a generic matrix with variables $x_{ij}$ one can restrict layer $i$ to the letters $x_{ij}$ of that row. This leaves every coefficient on a row-ordered word unchanged and needs no extra edges.

[The subset construction](subset/) attains the edge and vertex bounds simultaneously for all nonzero subset weights. It includes the row-ordered permanent, Cayley determinant and inversion twists.

## A local inequality

Choose $r>0$ histories. Denote the residual matrix at history $d$ by $F_d(x,y)$ where $x$ is one new letter and $y$ is a future observation. Assume the histories have minimum rank distance $b>0$. This means **every** nonzero coefficient vector gives a combination of the $F_d$ of rank at least $b$. A transition with $m$ left states factors the entries as

$$
F_d(x,y) = \sum_{u=1}^m P_{du}\sum_{v\in N(u)} A_{uv}(x) Q_v(y).
$$

We allow arbitrary mixing $P$ of histories, sharing of the right states, arbitrary suffix functions and signed cancellation. Then $m\ge r$ and

$$
\sum_u |N(u)| \ \ge\ b+(r-1)\left\lceil\frac{b}{m-r+1}\right\rceil .
$$

Indeed select any fewer than $r$ states. A nonzero combination of the histories annihilates their columns in $P$. The surviving edges each contribute at most one to the matrix rank. Thus every deletion of $r-1$ states leaves at least $b$ edges. Delete the $r-1$ largest degrees. Each deleted degree must be at least the ceiling of the average required of the survivors. This proves the bound. If $m=r$ we can isolate any state by deletion.

For the permutation application choose one prefix for each $k$-set $S$ of letters. In the matrix of that history use all $n-k$ unused letters as rows. For each of them choose a suffix completing it to a permutation. Every off-diagonal entry repeats a letter, regardless of the history. On the diagonal only the history for $S$ contributes. This gives distance $n-k$ by selecting a history with a nonzero coefficient. The cut ranks force at least $\binom nk$ vertices per layer. At total equality every one of these bounds is tight, so the degree conclusion applies throughout.

## What changes with more states?

Over the binary field take residual matrices $I$ and $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$. Every nonzero combination has rank two. Two states require at least four edges. With three states use one edge per state for the two diagonal units and the all-ones matrix. The first two units sum to $I$, the first and the all-ones matrix sum to the second residual. Both lower bounds are attained here. This example concerns the general transition inequality. It leaves open how much extra width can help on permutations.

[Nisan's cut theorem](https://doi.org/10.1145/103418.103462) and the [CSLib determinant development](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/DeterminantBounds.html) supply the context for the vertex bound. Without controlling the number of left states the local inequality gives the familiar $b+r-1$ tensor bound of Kruskal, discussed by [Byrne, Neri, Ravagnani and Sheekey](https://doi.org/10.1137/19M1253964). The refinement here keeps the grouping of edges by left state and tests the residual matrices on permutation completions. A general arithmetic circuit can reuse computed polynomials across cuts and need not admit this factorization at the given cost.

## Checks

From the repository root run

```sh
python3 -B tools/witness-rigidity/compatible/priced/permutations/edges/check.py
cd lean/mettapedia
lake build Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthCost
lake env lean ../../tools/witness-rigidity/EdgeWidthAudit.lean
```

The independent control checks all 210 independent ordered pairs of binary two-by-two matrices, 196 degree minimizations under the deletion constraints and 11,205 selected permutation entries through $n=6$. The Lean dependency order in `EdgeWidth` is

- `Tests.distance` and `edge_rank` give the minor and factorization tests.
- `deletion`, `minimal`, `many` and `tradeoff` give the width-dependent inequality.
- `samples` and `extraction` specialize to permutation support, with `extra` for wider layers.
- `Program.one_step` and `Program.cut_le` derive the required factorizations from the path semantics.
- `Program.vertex_floor`, `Program.tight`, `Program.at_least` and `Program.cost_floor` give the global result.
