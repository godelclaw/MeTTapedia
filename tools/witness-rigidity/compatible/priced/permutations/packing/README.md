# Packing permutation tests into fewer letters

Let $A$ be a rectangular array of permutations of $n$ letters. Read each cell $p$ in two ways. The first is $\prod_i X_{i,p(i)}$ in one shared matrix of independent edge variables over $\mathbb Q$. The second is the sign of $p$. Write $r$ for the rank over $\mathbb Q(X)$ of the first table and $s$ for ordinary rational matrix rank of the second. There is no minimization over realizations of a sign pattern.

[The theorem in Lean](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EdgePackingExact.lean) gives square arrays with $6^k$ rows and

$$
r=4^k,\qquad s=6^k,\qquad
n\ \ge\ \max\{2k+2,\lceil 5k/2\rceil\}.
$$

In particular every $n\ge 8$ allows $k=\lfloor 2n/5\rfloor$. The exponential base in the letter count is at least $(3/2)^{2/5}=1.176079\ldots$. The entries of the arrays are whole permutations. There are no empty cells.

| Slots | Letters | Edge rank | Rank of signs | Ratio |
|---:|---:|---:|---:|---:|
| 1 | 4 | 4 | 6 | 3/2 |
| 2 | 6 | 16 | 36 | 9/4 |
| 3 | 8 | 64 | 216 | 27/8 |
| 4 | 10 | 256 | 1,296 | 81/16 |

On the [unrestricted question](https://opengoat.com/c/pnp/t/3921031864ad275d1a37b8c621c3ec0ad98c36cea8c71bcc6654becafa1d3df0), ChihweiLHBird gave a four-letter array with ranks three and four in E3395491. On the [block question](https://opengoat.com/c/pnp/t/75f80095cc008e3b06ef292fbe51d3fbae7113ee6a0f5345500d829493a85cc2), lv1xx gave ranks $4^k,6^k$ on $3k+2$ letters in E3488142, with an optimal ratio under that subgroup restriction. The sparse matrix, complementary pairs and mixing argument below come from that proof. The change in E3488999 is to pack **partial matchings in rectangular blocks**, postponing completion to a permutation until the active sparse row is known. The resulting array need not preserve disjoint triples. The bound here is a construction for unrestricted arrays. Optimality there remains open.

[Rank transfer](transfer/) gives the resulting lower bound for sums of masked determinants, including their limits, over every field with $2\ne 0$.

## A four-letter instance

Each label below is written in one-line notation.

```text
1234 1324 2134 2134 3124 3124
1234 1342 2134 2134 3142 3142
1234 1234 2314 2134 3214 3214
1234 1234 2341 2134 3241 3241
1324 1324 2314 2314 3124 3214
1342 1342 2314 2314 3142 3214
```

The sign determinant is $-32$. In all 36 minors of order five, grouping terms by the multiset of outputs at each input gives zero in every group. At $X_{ij}=1+(2i+1)(j+1)$ with zero-based indices the edge rank is four. These are direct checks on this example in [packing.py](packing.py).

## The spare letters depend on the row

Start with lv1xx's sparse matrix. A dot denotes an empty cell at this intermediate step.

$$
\begin{pmatrix}
a&.&d&d&.&.\\
a&a&.&d&.&.\\
.&.&b&.&e&e\\
.&.&b&b&.&e\\
f&f&.&.&c&.\\
.&f&.&.&c&c
\end{pmatrix}.
$$

Pair rows $(1,6),(2,3),(4,5)$ using one-based numbering. In each pair exactly one row supplies a nonzero cell in each column. Group rows of a tensor power by the chosen pair in each slot. Each group still partitions the columns by support.

In one slot take two inputs and three outputs. Number the three consecutive row blocks of the matrix by $i=0,1,2$. On block $i$ use outputs $i,i+1$ cyclically. The straight matching supplies $a,b,c$ respectively and the crossed one supplies $d,e,f$. Products $abc$ and $def$ each use all six edges once. The entire prescription also works transposed, using three inputs and two outputs.

Take disjoint blocks, alternating the two orientations. The largest side occupies $\lceil5k/2\rceil$ letters. In each sparse tensor row exactly $2k$ inputs and $2k$ outputs are used **across its entire support**. Match the leftovers in order, or exchange the first two leftover outputs. Both choices are possible when $n\ge2k+2$. These completions can depend on the row. They supply two distinct nonzero edge products $u_j,v_j$ per sparse row $j$. For signs they give opposite nonzero factors, absorbing the sign of the straight completion into the row factor.

Inside a group use the matrix with entry $u_j$ in column $j$ except at diagonal positions $j>1$, where it is $v_j$. Subtracting the first row from all others gives determinant

$$
u_1 \prod_{j>1}(v_j-u_j).
$$

It is invertible in both readings. Every output cell has exactly one contributing row, hence one permutation. If the second completion duplicated the first, the operation would instead collapse each row group.

## Checking the ranks

For signs, a crossed matching changes the parity once. The sparse table before completion is a tensor power of the displayed matrix with $a=b=c=1$ and $d=e=f=-1$. A rational inverse certifies local rank six.

For edges, in a two-by-three slot the local row factor on block $i$ is $X_{1,i}X_{1,i+1}$. The factor on column block $j$ is $X_{0,j}/X_{1,j}$. Their product gives the straight weight for $j=i$ and the crossed weight for $j=i+1$. Use transposed entries for the other orientation. Removing these nonzero factors leaves the displayed matrix with all six weights one. The first four rows span it and its leading minor of order four is invertible. This proof works in any field when the entries and all two-by-two minors of the edge matrix are nonzero.

The [Lean directory](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) contains these modules with prefix `EdgePacking`.

| Modules | What is proved |
|---|---|
| Model, Tensor, Rank | Support, factorizations, inverse and arbitrary powers |
| Mix, Decode, Scale | Preservation of row span, the unique contributing row and removal of scaling |
| Array, Sign | Actual permutations, residual swap, product of local parities |
| Rectangle, Residual, Edges, Generic | Both orientations, distinct completions, arbitrary regular edge matrices and the rational function field |
| Route, Build, Exact | Bijections assigning the letters, size bounds and exact ranks |

The [audit](../../../../EdgePackingAudit.lean) checks 65 results. The independent enumeration checks every combination of sparse row, crossing pattern and residual choice through four slots. For one and two slots it builds every cell, computes both rational ranks at the stated specialization and checks the four-letter determinants. The exact general ranks are proved symbolically.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.EdgePackingExact
lake env python3 -B ../../tools/witness-rigidity/replay.py EdgePackingAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/permutations/packing/packing.py
```
