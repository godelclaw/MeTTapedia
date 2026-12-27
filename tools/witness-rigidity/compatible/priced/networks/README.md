# Reachable states, rank and shared computation

A layered branching program can forget most of its past at any one cut and still have high rank across a split of its **inputs**. The distinction is where the split crosses the computation. Each time the computation changes sides, the state there can matter. If it changes sides several times, the whole tuple of states must be realizable on one path.

Consider $d\ge1$ matrix factors with entries of the form $A_i(x)+B_i(y)$. Fix a source and a sink. Evaluate their product entry at any finite lists of $x$ and $y$ inputs. If the internal widths are $w_1,\ldots,w_{d-1}\ge1$, the exact maximum rank over **any field** is

$$
2\prod_{i=1}^{d-1}(1+w_i).
$$

For constant width $w$ this is $2(w+1)^{d-1}$. Zero-one inputs suffice for attainment. Input lists and the number of variables are unrestricted. Arbitrary local computation and reuse of the same inputs on one side are allowed.

[OpenGoat's question](https://opengoat.com/c/pnp/t/248d8c11c70f1a5d8bfcace1597edac6b1a707f3247f1341fe3386e8be39fcc6) asks for the maximum over the rationals. The construction in the-biKing's [small cases](https://opengoat.com/c/pnp/t/3799db380f31a5b54eea6cc6d106637ed9727e903ddae250ca43d3fd77e99c50) uses a fresh pair of variables per edge. The general proof below gives a matching upper bound, an explicit finite evaluation set, and an exact version for sparse graphs. The [written finding](https://opengoat.com/c/pnp/events.json?after=3428629) is event 3428977.

## One identity for arbitrary weights

Let $I$ be the set of sites, $E$ the alphabet of local choices and $c:E^I\to K$ a tensor over a field. For $S\subseteq I$, flatten $c$ into a matrix $C_S$ with rows indexed by the choices on $S$ and columns by the choices on its complement. Form

$$
M_{xy}=\sum_{p\in E^I} c(p)\prod_{i\in I}
\big(X_{i,p_i}(x)+Y_{i,p_i}(y)\big).
$$

**The maximum rank of $M$ is $\sum_{S\subseteq I}\operatorname{rank} C_S$.** All terms in this sum are realized simultaneously.

Expanding the product gives a coefficient matrix indexed on each side by partial words. Only complementary domains interact. After grouping rows and columns by their domains, its blocks are exactly the $C_S$. This remains true for rank if each partial word is repeated using all possible full-word extensions. Evaluation multiplies this matrix by the two matrices of partial monomial values.

For each partial word use a point that sets its selected symbols to one and all remaining symbols to zero. A partial monomial evaluates to one precisely when it is a restriction of that point's word. The resulting square change of coordinates has diagonal entries one. Any nonzero off-diagonal entry strictly increases domain size. The matrix is invertible, including in positive characteristic. This proves attainment without a genericity assumption or a random choice of points.

## When a state is exactly a distinction

Let $P$ be the valid words and take $c=1_P$. Write $p|_S q$ for the word using $p$ on $S$ and $q$ elsewhere. A trace $\tau_S$ records shared information. The key condition on **valid** words $p,q$ is

$$
P(p|_S q)\quad\Longleftrightarrow\quad \tau_S(p)=\tau_S(q).
$$

Then the following three numbers agree.

1. The number of traces attained on valid words.
2. The rank of $C_S$ over any field.
3. The worst minimum number of representatives over submenus of full words, for the continuation relation $P(p|_S q)$ and **any fixed linearly ordered row prices**.

Choose one valid representative per trace. Pairing representatives with themselves gives an identity minor and a private continuation for each row, even with arbitrary prices. Conversely any nonzero row has a valid completion. Its trace determines that row, so the chosen rows span all nonzero rows. For fixed ordered prices the [triangular rank bound](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SpokeFitRank.lean) supplies the matching upper bound. This connects rank directly to the [priced representative theorem](..). For incomparable prices or prices depending on the continuation the private lower bound still holds.

[Several compatible states](shared/) lead to a different formula. Each nonempty set of states that can succeed together contributes at most the product of their local ranks. The sum is sharp with independent offers and requests.

### Local tests and network saturation

Sites can be linked in any graph. Each site chooses an allowed local symbol, and each link tests equality of a state read at its two ends. A valid word's trace consists of exactly the states on the links crossing the cut. Uncut links and local tests are inherited from one of the two words. Crossing links pass precisely when the states agree.

Give link $h$ a nonempty finite set $W_h$ containing its attainable states. Its contribution to the cut capacity is $|W_h|$ when it crosses, one otherwise. Multiply these factors and sum over cuts. This bounds evaluation rank. For loopless networks the following are equivalent.

* The maximum rank equals this sum of capacities.
* Every cut isolating a single site realizes all allowed combinations on its incident links.
* Every assignment of states to all links has a simultaneous realization.

The last implication needed for equivalence is local. Given an assignment to all links, choose for each site a valid word realizing its requested incident states. Keep only the symbol at that site. The selected symbols pass the local tests and agree on every link.

A self-loop never crosses a cut. A constant false state on a loop with allowed set $\{0,1\}$ saturates all cuts but cannot realize the true state. This is a checked counterexample to dropping the loopless hypothesis.

### Chains, sparse graphs and switching

Take sites to be edge steps of a layered graph. A local symbol is the pair of endpoints of an allowed edge. Consecutive steps must agree on their shared vertex. For a set $S$ of steps mark those steps by $X$ and the remaining steps by $Y$. The trace is the tuple of vertices at changes of mark.

For a fixed sparse graph the exact rank maximum is the sum, over all markings, of the numbers of distinct **reachable tuples**. This includes the empty tuple only if a path exists. For a complete graph every internal vertex sequence is possible. A marking corresponds bijectively to its initial mark and its set of changes. Summing the product of the widths at those changes gives the displayed formula.

There is also a smaller triangular evaluation certificate. Choose one path per marking and reachable tuple. Its row point activates only its $X$ edges and its column point only its $Y$ edges. A nonzero entry for row marking $S$ and column marking $T$ requires $T\subseteq S$. Within one marking exactly one edge per step is active, and they concatenate precisely when the two tuples agree. Order by increasing marking size. The diagonal blocks are identities. The [finite check](check.py) uses these smaller certificates independently of the formal proof by partial words.

## Where transfer fails

* With arbitrary mixed functions, a single scalar factor $[x=y]$ realizes an identity matrix at width one. The additive separation condition carries real force.
* An inequality test between two three-valued symbols admits no trace equality of the stated form. Splicing $(0,1)$ with $(1,2)$ in one direction gives a valid pair, and reversing the splice gives an invalid pair. The two-site tensor has rank sum eight over the rationals and six in characteristic two.
* A rank sum exponential in depth can already come from a narrow program. Using it against arbitrary circuits would require an independent bound on how they decompose across the observed split. These results alone imply no unrestricted circuit lower bound or resolution of P versus NP.

## Comparison and verification

[Forbes, Shpilka, Tzameret and Wigderson, Section 3](https://www.ias.edu/sites/default/files/FoShTzWi21.pdf#page=19) discuss coefficient spaces, evaluation and Nisan matrices. The interpretation of the iterated matrix multiplication tensor as a regrouping of identity tensors appears in [Riffle Rank, Definition 2.6 and Lemma 3.5](https://users.cs.duke.edu/~br148/riffle-rank.pdf#page=6). The bond product bound is related to [tensor network cut bounds](https://arxiv.org/abs/1508.04644). Here all local symbols remain visible in the tensor, every link is an equality test, and the final rank sums over every marking. The sparse trace count, price correspondence and singleton saturation test use those hypotheses. No general equality of quantum max-flow and min-cut is assumed.

| Modules in [WitnessRigidity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity), with prefix `SwitchCut` | Proof dependencies |
|---|---|
| Blocks → Masks → Evaluation → Basis | direct sum, partial words, arbitrary tensor upper bound and attainment |
| Trace → Price | exact recombination, private patterns, `Separates.cut_eq_width` and `width_sum` |
| Network → Capacity → Gluing | reachable state formula, product bound, `Within.saturation` and `Within.maximal` |
| Changes → Chain | all widths, all markings, sparse and complete graphs |
| Route → Product → Controls | ordered matrix product, `product_bound`, `product_attained`, separating examples |

Run from `lean/mettapedia` with the project dependencies.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SwitchCutControls
lake env python3 -B ../../tools/witness-rigidity/replay.py SwitchCutAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/check.py
```

[The independent checks](check.py) evaluate the triangular minors and compute coefficient ranks over the rationals and fields of orders two and three. They include all $256$ subgraphs on widths $(1,2,2,1)$, all $256$ binary tensors of shape $2\times2\times2$, a signed tensor, and every triple of local relations on the three edges of a binary triangle. Of the $4096$ triples just one saturates every cut. The subgraph histogram is as follows.

| Maximum rank | 0 | 8 | 12 | 14 | 16 | 18 |
|---|---:|---:|---:|---:|---:|---:|
| Graphs | 161 | 68 | 20 | 2 | 4 | 1 |
