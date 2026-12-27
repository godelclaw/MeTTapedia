# The price of an additive choice of representative

An observer sees every proper marginal of a word of length $r\ge1$ on $q\ge2$ letters. For a table of integer counts, choose a signed representative with the same observations. Require that the choice depend only on those observations and commute with addition. What is the smallest possible worst-case amplification of the sum of absolute weights?

For six bits the answer at integer scale is **63**. With denominator 64 the answer is **63/32**. This gap comes from the representation requirement. On a domain restricted to observations of positive input laws, a nonlinear choice of a positive preimage always has amplification one. Such a choice need not commute with pooling data.

## Exact results

Use unnormalized units. An operator $P$ sends integer tables to integer tables, is additive, and has two properties.

1. Its visible marginals are $D$ times the input marginals.
2. Inputs agreeing on those marginals give equal outputs.

For $D\ge1$ this implements a choice with denominator dividing $D$. Let $C$ be the least integer with $\|Pw\|_1\le C\|w\|_1$. Testing unit atoms suffices by additivity, so even restricting inputs to positive atoms witnesses the lower bounds. The normalized price is $C/D$.

| Regime | Best possible $C$ |
|---|---|
| Any alphabet, $D=1$ | $2^r-1$ |
| Two letters, every $D$ | $D+(2^r-2)\lceil D/2^r\rceil$ |
| Any alphabet, $q^r\mid D$ | $D+(2^r-2)D(q-1)^r/q^r$ |
| Two coordinates, $q\ge3$, $D=q-1$ | $3D-2$ |

For general $D$ we prove
$$
C\ \ge\ D+(2^r-2)\left\lceil \frac{D(q-1)^r}{q^r}\right\rceil .
$$
For $r\ge2$ the bound **without rounding** is attainable exactly when $q^r$ divides $D$. Taking a common denominator for any rational matrix gives the rational optimum. The table leaves intermediate nonbinary cases open.

Even on an arbitrary downward closed family, a minimal missing set of size $t$ forces $C\ge 2^t-1$ at integer scale. This extends the [sparse projection bound](../) to every additive choice, with no support restriction.

## Why the trace matters

Write $e_a$ for a unit atom and $u_a=D-(Pe_a)(a)$. Let $R$ be the integer projection obtained by choosing a single reference. Then $PR=P$ and $RP=DR$. Interchanging two finite sums gives $\operatorname{tr}P=D\operatorname{tr}R$. For an arbitrary visible family $F$, the diagonal of $R$ counts exactly the words differing from the reference on a set in $F$, so its trace is $\sum_{S\in F}(q-1)^{|S|}$. For all proper subsets this yields
$$
\sum_a u_a = D(q-1)^r.
$$

Now test $De_a-Pe_a$ against the sign $(-1)^{\#\{i:b_i=a_i\}}$ on each word $b$. Expanding the product leaves only the full interaction. Every proper marginal cancels. Its variation is at least $2^r|u_a|$. Separating out the value at $a$ shows
$$
\|Pe_a\|_1 \ge (2^r-1)|u_a| + |D-u_a| \ge D+(2^r-2)u_a.
$$
Some integer $u_a$ reaches the ceiling of the average. Equality without rounding forces every deficit to equal that average when $r\ge2$. Coprimality gives the divisibility condition.

For the minimal missing set result, the same sign test uses only the coordinates in that set. If every column preserved its missing marginal, additivity would preserve it on every input. An atom differing everywhere from a reference and its sparse projection agree on every visible set and differ on the missing marginal. Some column must therefore change an integer entry there by at least one.

## When mixtures suffice

Sum $D$ reference projections, allowing repetitions. Define the load of $a$ to be the number of references differing from $a$ in **every** coordinate. The diagonal deficit is that load. The lower bound for each column equals its triangle inequality upper bound. The exact cost of the mixture is
$$
C=D+(2^r-2)\max_a\operatorname{load}(a).
$$
Equal multiplicities attain the unrounded lower bound. On a binary alphabet each word has just one opposite. Distributing the references as evenly as possible attains the rounded bound for every $D$.

## A case where mixtures lose

With $q\ge3$ letters, two coordinates and $D=q-1$, every mixture misses at least one letter in each coordinate. Combining two missing letters yields a word opposite to every reference. Hence every mixture costs $3D$. The following operator costs $3D-2$, which is optimal among all additive choices.

Fix a letter $o$. With $e_{ij}$ denoting a unit cell, return
$$
P e_{ij} =
e_{oo}+\sum_{x\ne i}(e_{ix}-e_{ox})
+(q-2)e_{oj}+e_{jj}-e_{jo}.
$$
The two variable parts depend separately on $i$ and $j$, hence the output depends only on row and column totals. Summing along the axes gives the required marginals. If $i=o$ the sum vanishes. Otherwise the $x=o$ term cancels the initial cell. If $j=o$ the last two cells cancel. If $i=j\ne o$, $-e_{jo}$ cancels $e_{io}$. With three different letters the $x=j$ term removes one copy of $e_{oj}$. In each case the absolute sum is at most $3D-2$.

## Checks and context

The [trade literature](https://arxiv.org/abs/1810.02296) gives a related minimum-volume argument for equal low-order counts. The [classical averaging argument for minimal projections](https://msp.org/apde/2025/18-2/apde-v18-n2-s.pdf#page=253) explains the role of symmetry in the continuous problem. Averaging over all relabelings can introduce denominators. Here the trace and the signed test work at a fixed integer scale, and the two-coordinate construction shows why averaging a few anchors can be suboptimal. These are bounds on additive representations of observations. They impose no general lower bound on computation time or Boolean circuits.

`python3 -B check.py` checks the formulas on 258 binary instances and all two-coordinate constructions for $3\le q\le14$. For $q=3,D=2$, every integer column of mass two and variation at most four is the difference of three positive units and one negative unit. After testing its marginals, five possibilities remain per column. Additivity and dependence on the two marginals determine the entire matrix from the first row and column of inputs. Of $5^5=3125$ choices exactly 18 are optimal maps. All 45 unordered reference pairs cost six. The count of 18 is a separate finite computation.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionMissing
lake env python3 -B ../../tools/witness-rigidity/replay.py IntegralSectionAudit
```

| Logical step | Declarations in `IntegralSection` |
|---|---|
| Atom test and trace | `budget_iff`, `Scaled.trace_eq`, `Scaled.total` |
| Lower bounds | `trade`, `Scaled.column`, `lower`, `rational_lower`, `Scaled.missing` |
| Attainment | `mix_cost`, `certificate`, `unit`, `binary`, `uniform`, `tight_iff` |
| Beyond mixtures | `Pair.scaled`, `Pair.upper_bound`, `Pair.optimum`, `strict_gap` |
