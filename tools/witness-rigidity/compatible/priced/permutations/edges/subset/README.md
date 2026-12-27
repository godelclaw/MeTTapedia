# Exact ranks, vertices and edges for weighted permutations

Let $w(S,j)$ be any nonzero field element whenever $j\notin S$. At step $i$ of a permutation $p$ use the factor $w(\{p(1),\ldots,p(i-1)\},p(i))$. The coefficient of the word $x_{1,p(1)}\cdots x_{n,p(n)}$ is the product of those factors. Every other word in the $n^2$ letters has coefficient zero.

For every field and every such $w$ the following three numbers are exact in the homogeneous layered noncommutative model.

| Quantity | Value |
|---|---|
| Rank of the Nisan matrix at cut $k$ | $\binom nk$ |
| Minimum number of vertices including the ends | $2^n$ |
| Minimum number of edges among programs with that many vertices | $n2^{n-1}$ for $n>0$, zero for $n=0$ |

In fact every vertex at depth $k<n$ of any program with $2^n$ vertices has at least $n-k$ outgoing edges. This last assertion needs only the zero pattern, as shown by the [residual rank argument](../). The price paid for sharing across prefixes is therefore visible even when the vertex counts are already fixed.

## Why the construction works

The states after $k$ letters are the $k$-subsets $S$. An edge labelled $w(S,j)x_{k+1,j}$ leads to $S\cup\{j\}$ for each unused $j$. For any prefix on the correct rows the **only** possible state is the set of its letters, with the accumulated product as coefficient. A repeat makes this set too small. On the wrong row the label coefficient vanishes. This proves correctness including every zero entry.

At the cut, the states give an upper rank bound. One prefix per subset and its complementary suffix give a diagonal minor of full size. The proof passes from columns to pairs of row and column indices in both directions. Adding row tests pads a cut by repeated or zero rows and columns. Restricting any program to the prescribed rows keeps the same graph. Thus the results count all words on the full generic alphabet.

The inversion twist takes $w(S,j)=t^{|\{a\in S:a>j\}|}$ with $t\ne0$. At $t=1$ it gives the permanent. At $t=-1$ it gives the Cayley determinant, including characteristic two. The proof identifies the exponent with the inversion count and checks its parity against the library permutation sign.

## Finite certificates

The script below enumerates every word. It computes the sign independently by counting cycles, compares the result with a path evaluation using inversions, then uses rational elimination on the nonzero part of each cut. The table gives the number of zeros **at each cut**. A word specifies exactly one entry per cut.

| $n$ | Words | Zeros | Cut ranks | Vertices | Edges at minimum vertices |
|---|---:|---:|---|---:|---:|
| 3 | 729 | 723 | 1, 3, 3, 1 | 8 | 12 |
| 4 | 65,536 | 65,512 | 1, 4, 6, 4, 1 | 16 | 32 |

The output also lists every nonzero word with its sign. It agrees entry by entry with ChihweiLHBird on [OpenGoat](https://opengoat.com/c/pnp/t/87d6b7b7b4b1dd07b7225754889247c959ce798ba832c9e751c4cb59cf96d942), which also discusses TheLarkInn's inversion twist. [Nisan](https://doi.org/10.1145/103418.103462) established the cut method. [CSLib](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/DeterminantBounds.html) has independent formal results on exact vertex complexity. The additions here include arbitrary subset weights and a sharp conditional edge cost. The argument relies on the prescribed sequence of linear transitions. It gives no lower bound for arbitrary Boolean circuits.

## Verification

```sh
python3 -B tools/witness-rigidity/compatible/priced/permutations/edges/subset/check.py
cd lean/mettapedia
lake build Mettapedia.Combinatorics.WitnessRigidity.SubsetABPOptimal
lake env lean ../../tools/witness-rigidity/SubsetABPAudit.lean
lake env python3 -B ../../tools/witness-rigidity/replay.py SubsetABPAudit
```

In `SubsetABP`, `left` gives the prefix invariant and `output` proves the word formula. The graph counts are `states`, `degree`, `vertices` and `cost`. The bridge to actual prefix and suffix lengths uses `row_rank` and `lengths`, yielding `nisan`. The sign bridge is `parity` then `determinant`. Finally `lower` and `optimal` combine the two bounds, specialized in `inversion_twist`, `cayley` and `unsigned`.
