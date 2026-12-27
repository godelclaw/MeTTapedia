# Which Boolean observations preserve one comparison?

Let $Q:X\times Y\to\{0,1\}^I$. Two parties see $x$ and $y$ separately. A test is a **single comparison** if it has the form $L(x)\ge R(y)$ for arbitrary integer-valued functions. Assume $X$ finite. There is no bound on local computation. All theorems below concern exact answers on the entire product.

The following conditions are equivalent.

1. Every integer affine threshold of the bits of $Q$ is a single comparison.
2. Every $p\wedge(q\vee r)$ is a single comparison, where $p,q,r$ are signed literals of the output bits. Repetitions are allowed.
3. On every rectangle, with diagonals $a,b$ and $c,d$ of output vectors, either some adjacent corners agree or $a+b=c+d$ coordinatewise over the integers.

In particular, tests of **three** coordinates always suffice, and sometimes two do not. In the [Lean development](../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ComparisonThree.lean), see `three`, `square_test` and `necessary_three`. The finite-cube score definition is equivalent to the usual integer weighted sum plus a constant by `affine_iff`. The proof uses the increment along each coordinate at the zero vector and shows that this increment is unchanged when other bits are set.

## Proof

A test is a single comparison iff two accepted diagonal cells always have at least one accepted opposite cell. This is the classical [Ferrers relation property](https://www.sciencedirect.com/science/chapter/bookseries/abs/pii/S016750600680004X), equivalently nested accepting rows. In the reverse direction, let $L$ count the rows contained in the given row, including ties. Let $R$ be one plus the number of rows missing the given column. An accepting row contains every row missing the column and also contains itself. Every row inside a rejecting row misses that column. This proves the equivalence even with infinitely many columns. It also shows that allowing arbitrary real messages gives exactly the same tests. See `ordered` and `ferrers.ranks`.

Assume (3). An equal edge immediately precludes an alternating square. If diagonal sums agree, the sum of any affine score agrees as well. A threshold cannot separate the two diagonals. This proves (1). Condition (2) follows by using weights $2,1,1$ on literal truth values with threshold three.

For the converse, assume all probes in (2) pass. Consider a square without an equal edge. Suppose some literal $p$ is true at both $a,b$. Since $a\ne c$, choose $q$ true at $a$ and false at $c$. Since $b\ne c$, choose $r$ true at $b$ and false at $c$. The probe accepts $a,b$ and rejects $c$. It must accept $d$, so $p$ holds there too. Exchanging $c,d$ gives the same conclusion for $c$. Apply this in both directions. Each coordinate is constant or takes the two different values on each diagonal. This proves (3).

## Retaining inputs and merging histories

Suppose changing either input with the other fixed always changes the visible vector. Then (1) is equivalent to **each bit being a function of one party alone** (`separate.iff_local`). No equal edge is possible on a nondegenerate square. Each bit therefore has zero mixed differences. If a row varies between two columns, every other row must make exactly the same change. The two values are Boolean, so all rows agree on those columns and hence everywhere. Conversely each one-party bit has zero mixed differences. For a one-hot encoding of colours the same conclusion holds for the entire colour, even if owners were allowed to differ by indicator (`colour_test`).

If inputs can merge, the distinction matters. A single AND bit passes all affine thresholds but depends on both parties (`collapse`). If the visible bits are $x,y,x\wedge y$, **every** pair passes all affine thresholds. The triple fails because $x+y-2(x\wedge y)\ge1$ is XOR. Thus the bound of three is sharp even with the two input bits retained.

There are three different requirements on reuse.

* For a given score $f$, all its thresholds pass iff $\min(f_{00},f_{11})\le\max(f_{01},f_{10})$ for every oriented square (`thresholds`). Nonlocal summands can cancel. AND and OR add to the sum of the two inputs (`cancellation`).
* For all affine scores, condition (3) is exact.
* For **all** predicates of the visible vector, every square must have an equal edge. Otherwise the predicate selecting precisely the two diagonal images fails (`unrestricted_iff`). In particular this stronger condition fails on any separately injective map when each side has at least two inputs.

This is a test of a particular substitution, with one round and arbitrary local messages in the sense of [Fleming et al., Definitions 2.5–2.6](https://arxiv.org/pdf/1703.02469). The [OpenGoat discussion](https://opengoat.com/c/pnp/t/354a6f4a167af936c3ae49d8c7255f9b1b79c30367d129d39b44308e1b7826b5) motivates checking all linear inequalities through one colouring. The nested-row criterion and one-party sufficient condition are standard. Here the additional steps are the exact Boolean square test including collapsed edges, its sharp three-literal certificate, and the recovery of one owner per colour. A particular proof may use fewer comparisons than the full class of tests. Failure of a universal substitution gives no lower bound for such a proof or for unrestricted circuits.

## Independent finite checks

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ComparisonSharp Mettapedia.Combinatorics.WitnessRigidity.ComparisonReuse
lake env python3 -B ../../tools/witness-rigidity/replay.py ComparisonAudit
```

From this directory run `python3 -B check.py`. The program constructs all distinct threshold tables from weights between $-2$ and $2$ and all signed probes. It sorts rows by cardinality and checks neighbourhood inclusion directly, comparing each outcome to the square test. It uses global bit flips to fix the output at the first corner to zero. Counts restore all maps. The final column counts maps passing all pair tests while failing a three-literal probe.

| Input grid | Bits | Threshold tables | Probes | All maps | Pass | One-party bits | Separately injective and pass | Pair gap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 by 2 | 1 | 4 | 3 | 16 | 14 | 6 | 0 | 0 |
| 2 by 2 | 2 | 14 | 9 | 256 | 180 | 36 | 8 | 0 |
| 2 by 2 | 3 | 104 | 43 | 4,096 | 1,784 | 216 | 96 | 384 |
| 3 by 3 | 2 | 14 | 9 | 262,144 | 33,316 | 196 | 0 | 0 |
