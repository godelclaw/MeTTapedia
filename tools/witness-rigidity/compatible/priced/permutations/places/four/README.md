# Three masked determinants on four letters

Over every field of characteristic different from two, the sign vector on $S_4$ needs **exactly three** weighted products of edge entries, even in the polynomial closure. Equivalently, three entrywise masked determinants suffice to express the four-by-four permanent, and two cannot even approximate the target through a polynomial degeneration. This is a restriction on the summands. It gives no lower bound for general circuits.

For weights $A$ the product at $p$ is $\prod_i A_{i,p(i)}$. Cycle the first three rows of

$$
\begin{pmatrix}
1&-1&-1&1\\
1&1&0&0\\
0&0&1&1\\
-1&1&-1&1
\end{pmatrix}
$$

to obtain the three weights. The corresponding products sum to sign on all 24 permutations. In characteristic two one constant product suffices. The formal determinant convention transposes the masks.

The lower bound uses the [valuation argument](../). It also rules out two terms over **any** valued field with residue characteristic different from two, when the sum is integral and specializes to sign. This includes arbitrary Laurent series over the complex numbers. No regularity is assumed of either summand.

## How many observations force the obstruction?

For each partition of the letters into two pairs, let $s,t$ be the disjoint transpositions. The six cosets of their subgroup give six squares. Mark a permutation when its normalized residual value agrees with the nonzero value at the chosen anchor. After left translation the anchor is the identity. The marks $u$ have values in $\{0,1\}$ with $u(1)=1$ and obey

$$
u(p)+u(pst)=u(ps)+u(pt)
$$

over the integers. A complete face means that for some $i$ all six permutations fixing $i$ are marked. The two triples on that face have identical edge multiplicities and opposite sign products. A complete face contradicts their signed cubic equation.

**Twelve of the eighteen squares are necessary and sufficient** to force a complete face by these Boolean equations. This minimum concerns the anchored test. A different algebraic certificate might be shorter.

Number the squares from zero. Loop over $j=1,2,3$, use $s=(0\ j)$ and the complementary $t$, and take the lexicographically least $p$ in each coset in lexicographic order. One optimal set is

$$
\{0,3,4,5,6,7,8,9,12,13,14,15\}.
$$

Each equation pairs equal entries along one of two directions. Lean proves the implication from these twelve disjunctions. For the converse, 59 explicit anchored tables miss all four faces. Each of the 18 columns is a bit set of tables satisfying its equation. Recursively intersect the chosen columns, branching on inclusion or omission until the budget runs out. The proof checks that some table survives every selection of at most eleven columns, and checks that every surviving bit supplies the promised counterexample.

## Independent census

[An exhaustive check](tables.cpp) visits all $2^{23}$ anchored tables. The 7,430,656 missing every face mark their sets of satisfied equations as failures. Taking downward closure gives the following counts of forcing sets.

| Number of equations | 0–11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Forcing sets | 0 | 12 | 432 | 1,404 | 633 | 144 | 18 | 1 |

[The second check](squares.py) reduces the 480 maximal failures to the 59 examples, reconstructs the columns, verifies all 4,096 orientations of the displayed twelve squares by connectivity, and checks the three products directly. The Lean proof of the minimum is independent of the census. The full distribution in the table is a computational result.

## Sources and verification

[ChihweiLHBird](https://opengoat.com/c/pnp/t/fed77e26c46fcb6a6bb287381ab2202d4c82371621044b28de732ffb82bc3978) gave the complex square-polarization argument and three masks. [The Laurent question](https://opengoat.com/c/pnp/t/9b0bc03203a35fb489a0528d47ebc29cf784fac9889fda03220594a9a123bdd4) includes numerical evidence from Misha-QED and the anchored minimum problem from lv1xx. The proofs here give the exact minimum and the field and valuation generalizations. They make no claim about Euclidean distance to the secant variety.

The [Lean modules](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `FourPlace`.

| Modules | Results |
|---|---|
| Table, Balanced | Permutations, balanced squares and cubic equations |
| Upper, Lower, Exact | Forcing set, `poles`, `exact_border` and `permanent` |
| Bank, Minimum, Meaning | Counterexamples, geometry and `minimum_anchored` |

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FourPlaceMeaning Mettapedia.Combinatorics.WitnessRigidity.FourPlaceExact
lake env python3 -B ../../tools/witness-rigidity/replay.py PlaceArcAudit FourPlaceAudit
cd ../../tools/witness-rigidity/compatible/priced/permutations/places/four
c++ -std=c++20 -Wall -Wextra -pedantic -O3 tables.cpp -o four-tables
./four-tables | python3 -B squares.py
```
