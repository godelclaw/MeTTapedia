# Which witness must a leaf disclose?

Consider odd Tseitin search on $K_4$ with the two-entry index gadget. Alice holds one selector $x_e$ per edge. Bob holds two bits per edge, written $(b_e,b_e\oplus t_e)$. The selected values are $z=b\oplus (x\land t)$. The four charge bits have odd total parity. Write $T$ for the odd set of vertices whose incident XOR differs from their charge.

For the clause version an answer names a violated vertex, its three selectors and the three selected values there. There are $4\cdot8\cdot4=128$ possible labels. The following minima hold for **every** odd charge.

| Resource | Minimum |
|---|---:|
| Rectangles of allowed answers, with overlap permitted | 128 |
| Disjoint partition into such rectangles | 512 |
| Leaves of a deterministic communication tree | 512 |
| Bits communicated in the worst case | 9 |
| Leaves of a binary monotone separating formula | 512 |
| Depth of a binary monotone separating formula | 9 |

The cover statement follows directly. Each label defines a rectangle and is forced at some input. To force a given label, fix the star as prescribed and satisfy the other three vertices on the remaining triangle. Their residual charge has even parity. In the other five rows the lower and upper bounds are proved in Lean.

## Certificate

A signed weight assigns integers to input pairs. Give each allowed output a price. If the weight of every rectangle with this output is at most its price, the weight of the board is at most the sum of prices in any disjoint partition. This is the zero-error dual argument behind [Jain and Klauck's partition bound](https://arxiv.org/abs/0910.4266). A row set determines its maximum weight exactly. Keep all legal columns with positive subtotal on those rows. This works for arbitrary relations. With multiplicity $m$ the sum of leaf weights instead charges each entry $m$ times. An upper bound $r$ on multiplicity costs at most $(r-1)$ times the negative mass, pointwise.

For this lift use the following small dual.

| Slopes $t$ | $\lvert T\rvert=1$ | $\lvert T\rvert=3$ |
|---|---:|---:|
| All six edges | 2 | $-1$ |
| A triangle, with $T$ contained in that triangle | 1 | $-1$ |
| Otherwise | 0 | 0 |

For fixed $t$ and $x$, the three independent boundary equations give eight choices of $b$ per odd $T$. Thus each $(t,T)$ occurs 512 times. The total is $512(4+4\cdot2)=6144$.

Inside a rectangle with fixed output at $v$, the row set is described by a subset $A$ of the eight selector triples on the opposite triangle. **The same $A$ applies across all slopes.** Bob's star bits are fixed once the slope is known. His three remaining first bits give each initial violation set containing $v$ twice. Put $n=|A|$, write $q_i$ for the four antipodal pair occupancies, and let $d_j$ be the excess of zeros over ones on bit $j$ in $A$. The maximum weight on these rows is

$$
2\left(\sum_{j=1}^3 |d_j|+\sum_{i=1}^4\max(3q_i-n,0)\right).
$$

For the full slope the singleton $\{v\}$ occurs on one antipodal pair, since the kernel of the triangle boundary consists of the empty and full edge sets. A triangle through $v$ leaves one active opposite edge $j$. Its two nonzero column profiles, before duplication, are $\pm(-1)^{x_j}$. The triangle avoiding $v$ contributes zero. Maximizing the expression inside parentheses over all 256 masks gives the following table.

| $n$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 0 | 5 | 6 | 6 | 6 | 6 | 4 | 3 | 0 |

The leaf allowance is 12. Division gives 512. The Lean proof checks the residual column sums directly, including both copies, after proving the change of coordinates at every vertex.

## Attainment and scope

[ChihweiLHBird's OpenGoat argument](https://opengoat.com/c/pnp/t/21c4b855943c8f655117f33131208f304911043140f6c5423fec5a46b6d93240) established depth nine, using a forced-cell argument independently sharpened by ArasBacho. The signed certificate proves optimal **size**, including among arbitrary disjoint partitions. The upper bound formalizes the balanced protocol in that discussion. Alice sends the four cut selectors between two pairs of vertices. Bob identifies the pair containing an odd number of violations. Alice sends its internal selector. Bob sends the violated endpoint and two incident values. The charge fixes the last value. Every depth-nine protocol must therefore have all 512 leaves at depth nine.

For each coordinate Alice tests equality of the three selectors. Bob has a zero there precisely when the prescribed selectors yield the prescribed violating values. A binary monotone formula must accept all Alice vectors and reject all Bob vectors. The correspondence sends Alice nodes to OR and Bob nodes to AND, using constants to handle unreachable branches. Conversely Alice can follow a true OR child and Bob a false AND child. Both translations preserve depth and leaf count.

The [critical block sensitivity method](https://arxiv.org/abs/1311.2355) relates search and communication for suitable gadgets. Here the gadget and the exact output specification are part of the proof. Returning just a vertex permits more rectangles. The tally does not apply to a circuit sharing gates across paths, and gives no unrestricted complexity separation.

[Seven tests on the six-vertex lift](fractional) bound the power of every normalized signed rectangle proof for that instance.

[Returning only a vertex](vertex) takes exactly seven bits. The signed rectangle bound changes when a leaf can leave the selectors and values unspecified.

[The six-bit parity game](parity) illustrates a way past the ordinary signed score bound. Changing prices after reserving three-faces leaves 16 triples to check for the exact partition number 40.

## Verification

The [Lean modules](../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) are organized as follows.

| Modules | Results |
|---|---|
| SignedSearchDual, Tree, Section | Exact test, weighted lower bounds, change of coordinates and ambiguity |
| SignedSearchPaths, Send, Formula, Separation | Splicing, partitions and the two cost-preserving translations |
| ClauseLiftGame, Mass, Symmetry, Chart | Inputs, total mass and vertex-independent rectangle coordinates |
| ClauseLiftResidual, Rows, Lower | Sparse column test and the 512 lower bound |
| ClauseLiftCut, Protocol, Exact | Matching protocol and exact partition and communication minima |
| ClauseLiftCoordinates, Separator | 128 coordinates and the two formula minima |

[The independent check](check.py) evaluates every input pair at one charge, verifies transport to all eight charges, tests every label and row set, and checks all transcripts using Bob's original pair of bit strings. Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ClauseLiftSeparator
lake env python3 -B ../../tools/witness-rigidity/replay.py SignedSearchAudit ClauseLiftAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/budgets/protocols/search/check.py
```
