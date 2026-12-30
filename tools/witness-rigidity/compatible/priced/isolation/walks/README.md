# Nearly uniform sums after arbitrary erasures

A program may choose its inspected positions adaptively. A useful address map needs a bound that holds for every set of positions. We start with the distribution of a single sum and carry the bound through changes of coordinates and erasures.

## A pointwise estimate from finite averaging

Fix an integer $p\ge 2$. Sum $4p^8$ independent fair bits modulo $p$. At every residue the probability is between $(1-1/p^2)/p$ and $(1+1/p^2)/p$. In at most $p$ independent blocks, **every** vector of residues occurs and the probability of any event is at most $p/(p-1)$ times its probability under the uniform law.

Here is a short energy argument. Let $A$ average a function with its translate by one, and let $D$ subtract that translate. With $E(f)=\sum_i f_i^2$,

$$
4E(Af)+E(Df)=4E(f).
$$

Since $A,D$ commute, $E(DA^nf)$ decreases weakly in $n$. Summing the identity gives $nE(DA^nf)\le 4E(f)$. Start at a point mass. At the stated time, every adjacent difference is at most $1/p^4$ in magnitude. Walking around the cycle bounds the spread by $1/p^3$. The average probability is $1/p$. For $d\le p$ blocks the pointwise upper factors multiply, and $(p^2-d)(1+1/p^2)^d\le p^2$ by induction.

[WalkMixEnergy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixEnergy.lean) works for arbitrary permutations. [WalkMixCycle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixCycle.lean), [WalkMixResidue](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixResidue.lean) and [WalkMixAtom](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixAtom.lean) connect the energy estimate to actual finite counts. [WalkMixProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixProduct.lean), [WalkMixNear](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixNear.lean) and [WalkMixBlock](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixBlock.lean) prove the product estimate, the event version and preservation by surjections with equal fiber sizes. All arithmetic here is rational or integral.

For background see [Levin, Peres and Wilmer on mixing times](https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf). The walk here stays or moves **forward**. The polynomial length is a sufficient bound chosen for a simple pointwise argument.

Run `python3 -B residue.py` here for an independent calculation using cyclic polynomial multiplication. It checks small powers against binomial sums and the full stated lengths for moduli 2 through 5, including $1{,}562{,}500$ bits for modulus 5.

[Lean declaration audit](../../../../WalkMixBlockAudit.lean)

## Explicit columns surviving erasures

Let $p$ be prime, $d\le p$, $k=4p^8$ and $w=pk$. Use $w$ copies of each column

$$
(1,a,\dots,a^{d-1}),\qquad a\in\mathbb F_p,
$$

at distinct Boolean input positions. Take any subset $U$ of at least $(d+1)w$ positions. Sum the columns at the ones in $U$. The map from full Boolean words to $\mathbb F_p^d$ is surjective, and the fraction mapping into any event is at most $p/(p-1)$ times its uniform fraction.

Indeed at least $d$ column types have at least $k$ representatives in $U$. Otherwise the large types give at most $(d-1)w$ positions and the other types contribute at most $pk=w$. Reserve $k$ positions of each of $d$ such types. The [Vandermonde basis property](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/lectures/lect12.pdf#page=3) makes the sum over the reserved positions a bijective linear transform of the vector of independent residues.

To include the other positions, average over all ways of toggling the reserved bits. For each fixed starting word this gives a translate of the same law. For each fixed toggle mask the map on full words is a permutation. This double count preserves the bound without any assumption that reaching a particular machine state leaves the bits independent. For a state one must separately prove that its histories share a fixed set of inspected positions and lie in the relevant event.

[WalkMixRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixRows.lean), [WalkMixMove](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixMove.lean) and [WalkMixReserve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixReserve.lean) prove this argument for arbitrary embedded disjoint blocks and any bijective synthesis map. [WalkMixMany](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixMany.lean) counts the heavy types and [WalkMixPowers](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WalkMixPowers.lean) proves `powers_mix`.

Run `python3 -B powers.py` for 98 small bases, 2,373 shortened mask profiles and 40 exact distributions with varying numbers of extra columns. Over the composite modulus four, the two distinct columns indexed by zero and two realize just eight of sixteen vectors.

[Lean declaration audit](../../../../WalkMixPowersAudit.lean)

## Encoding the address with two residues

We use a different address table from the [binary construction](../addresses/README.md). Keep a first word on $I$, a key in a finite group $X$ and a data table indexed by $X$. Embed $X$ into $\mathbb Z/p$ and pad the data by zeros. The second word on $Y$ supplies a table with **one residue per key** and one shared low residue. The selected high residue and common low residue index the following Boolean output. There is no parity check.

| High | Output at low $t$ |
|---|---|
| 0 | Padded data at $t$ |
| 1 | Indicator of $t=0$ |
| 2 | One |
| Other | Zero |

For $p>3$ a translation taking one such table to another must be zero. Row 2 must map to row 2 or the data row. In the latter case row 1 would map to the all-zero row $-1$, which is impossible. The marker then forces the low translation to vanish. This proof even allows an all-one data row. Also, two different keys can be distinguished using only rows 2 and 3. See [PrimeTableMarker](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableMarker.lean) and [PrimeTableView](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableView.lean).

Require each first-word weight to be nonzero, with each weight occurring at most twice. As before the data and key together determine the first word. If $r$ first sites are still unread, the $R$ reachable keys now include the baseline obtained by setting all fresh bits to zero, **plus** the keys obtained by setting exactly one fresh bit. Thus $r+2\le 2|R|$, so $2^r p^2\le p^{|R|+1}$. A zero weight would invalidate this step. See [PrimeTableReach](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableReach.lean).

Let $U$ be the set of inspected second-word sites. Suppose sums on the other sites can realize every table, and sums on $U$ obey the preceding event bound. For fixed inspected sets, any one residual function occurs on a family $A$ of full words satisfying

$$
(p-1)p^2 |A|\le p\,2^{|Y|}.
$$

Indeed common continuations determine the first bits already inspected and the partial table at the reachable keys, including the shared low coordinate. Apply the event bound to that projection. Its $p^{|R|+1}$ possible values absorb the $2^r$ missing first bits and still leave a factor $p^2$. See [PrimeTableRead](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableRead.lean) and [PrimeTableMass](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableMass.lean).

Run `python3 -B marker.py` to test every table translation for moduli 4 through 7, with and without the singleton marker, and the reachable-key inequality on 14,260 masks. The table argument alone works for composite moduli.

[Lean declaration audit](../../../../PrimeTableMassAudit.lean)

## Counting without parity

Assume every column has nonzero low coordinate and that the event bound and surjectivity hold for **every** set of at least $k$ sites in $Y$. For any $n$ satisfying $2k+n\le |Y|$, a globally read-once program with $Q$ states for the table test satisfies

$$
(p-1)p^2 n\,2^{|I|}\le pQ .
$$

The result also holds with the number of residuals of any program in place of $Q$. The cost counts the states of the whole graph. In particular it allows merging of histories.

For counts $j$ of observed second-word positions with $k+j<|Y|$, every uninspected site is essential in the residual.

* For a fresh first bit, compare the two assignments differing there. If all common continuations give equal answers, the table comparison recovers the full first word in both cases. This contradicts the changed bit.
* For a fresh second bit, hold the first word fixed. Even after excluding this bit there are at least $k$ free sites left to vary the table. The two values of the bit change the low coordinate. Translation rigidity gives a distinguishing continuation.

The extra site in the second argument explains the strict inequality. An uninspected bit need only matter on **some** continuation. Once the essential sites are determined, the [layer argument](../addresses/README.md#counting-across-adaptive-layers) works for the $n$ consecutive counts starting at $k$. The factor $(p-1)/p$ comes from the cumulative event estimate, with no further cost for the number of possible observation masks.

See [PrimeTableToggle](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableToggle.lean), [PrimeTableSupport](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableSupport.lean), [PrimeTableVisits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableVisits.lean), [PrimeTableLayer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableLayer.lean) and [PrimeTableLower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableLower.lean). Run `python3 -B essential.py` to check 28 single-bit changes and 60 completion cases. A column changing only an unselected high coordinate can be invisible when the low-coordinate hypothesis is removed.

[Lean declaration audit](../../../../PrimeTableLowerAudit.lean)

## Explicit test and program

Let $q=2^\ell>b$ and take $b$ distinct nonzero addresses in $X=\mathbb F_2^\ell$. Use the [binary checksum and data encoding](../addresses/README.md#a-scan-with-one-final-query) on $b+\ell$ bits. Embed the addresses into $\mathbb F_p$ for a prime $p>\max(q,3)$. Set $d=q+1$, $w=4p^9$ and $m=pw$. Use the Vandermonde list with the constant coefficient as the common low coordinate. This coordinate changes by one on every added column. The remaining $q$ coordinates supply the high residues. The required guarantees hold with $k=(q+2)w$.

The physical scan stores a key and **two** residues, without materializing the full vector of $q+1$ sums. On finishing the original sites, it either returns a fixed answer or jumps to the second copy of the selected data bit. It uses

$$
Q=(m+b+\ell)\,q p^2+b+2
$$

states including both terminals. It reads no site twice on any physical input, even when copies disagree. Identifying the $b$ pairs gives a program on the same state set that halts with at most one repeated query on every input.

The lower bound for any globally read-once program on the identified inputs, provided $2k\le m$, is

$$
R\ \ge\ \frac{p-1}{p}\,(m-2k)\,q p^2\,2^b .
$$

Thus increasing $p$ reduces the fraction of layers lost at the ends. It also makes the input longer. The bound applies to the residual count even in programs that can freely reuse earlier information.

[PrimeTableColumns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableColumns.lean) chooses the low coordinate. [PrimeTableRegisters](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableRegisters.lean), [PrimeTableProgram](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableProgram.lean) and [PrimeTableMachines](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableMachines.lean) verify the scan, including the final lookup and size. [PrimeTableFamily](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableFamily.lean) combines both sides.

Run `python3 -B program.py` for a direct implementation on 35,072 physical inputs using one column of each type. It compares with materializing the table, checks mismatched copies and reaches all possible final positions on consistent inputs. The shortened list exercises the computation, without relying on the large-list erasure hypothesis.

[Lean declaration audit](../../../../PrimeTableFamilyAudit.lean)

## An arbitrarily close approach

For **every** $b\ge 1$ and integer $s\ge 1$, there is a double wiring with $b$ paired positions and a physical read-once program of size $Q$ such that every logical read-once program needs at least

$$
(1-1/s)2^b Q
$$

states. On a given run the physical program visits at most one pair in full. Every choice of the logical bits is allowed and the program also gives a well-defined answer on every physical input.

Choose $q$ as the smallest power of two greater than $b$. By Bertrand's postulate choose a prime

$$
s(2q+6) < p \le 2s(2q+6)\le C=s(8b+12).
$$

The first scan and final lookup together cost little enough that $Q\le(p+1)w q p^2$. The protected length is $(p-2(q+2))w$. In the ratio, $w q p^2$ cancels and the needed inequality is

$$
(s-1)(p+1)p \le s(p-1)(p-2(q+2)).
$$

The physical input length is at most $8C^{10}$ and the physical program has at most $8C^{13}$ states. For fixed $s$ these are polynomial in $b$. The constants and powers are very large. For example $b=8$, $s=100$ and $p=3803$ give a lower bound of $0.99027\cdot256$ on the ratio, using over $10^{36}$ sites. The [binary construction](../addresses/README.md#two-copies-attain-the-exponential-factor) uses far fewer sites for its constant fraction guarantee.

See [PrimeTableLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableLoss.lean), [PrimeTableRatio](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableRatio.lean), [PrimeTableChoice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableChoice.lean) and [PrimeTableSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableSharp.lean). The last file gives `sharp`, including a lower bound for the residual count with arbitrary reuse, and `Separation.factor` for globally read-once programs. The construction provides finite machines for each pair of parameters. It makes no uniformity claim.

Run `python3 -B sizes.py` for 1,536 parameter choices with exact integer counts. Two smaller primes illustrate the effect of losing the margins.

[Lean declaration audit](../../../../PrimeTableSharpAudit.lean)

## Exact supremum for the two optima

Let $F$ denote **minimum** globally read-once size, counting terminals. A signed wiring $p$ replaces each physical site by a logical bit, its complement or a constant. For every integer $b>0$,

$$
\sup_{p,g}\frac{F(g\circ p)}{F(g)} = 2^b .
$$

This holds under either of the following restrictions.

* At most $b$ distinct logical bits occur more than once.
* Exactly $b$ sites are doubled, all positively, and every other site occurs unchanged. Some physical read-once program for $g$ makes at most one repeated query after applying the wiring to its trace on **every physical word**, even an inconsistent one.

The second restriction asks for the existence of such an implementation. The denominator minimizes over **all** physical read-once programs. The supremum is never attained in either class. When $b=0$ the identity wiring attains one.

For the upper bound [projection of residual families](../residuals/README.md#cost-of-identifying-repeated-input-sites) gives
$F(g\circ p)\le 1+(F(g)-1)2^b$, strictly below $2^b F(g)$.
For the lower bound the constructed $Q$ is at least $F(g)$, so the preceding estimate works for the true ratio. Any rational number below $2^b$ is exceeded by taking $s$ sufficiently large. This proof works for every intermediate class of wirings and tests as well.

[PrimeTableMinimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableMinimum.lean) proves strictness. [PrimeTableExtremal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableExtremal.lean) defines the two sets of ratios and supplies the quantitative approximation. [PrimeTableSupremum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PrimeTableSupremum.lean) proves `IsLUB` over the rationals and nonattainment. The [earlier projection result of Bollig and Wegener](https://eccc.weizmann.ac.il/report/1995/042/download/) gives the conditioning bound and exponential separations. The [limited additional read hierarchy of Savický and Žák](https://www.sciencedirect.com/science/article/pii/S0304397598002199) addresses a related access restriction. Here the exact extremal quantity is the ratio of the two optimized graph sizes for fixed $b$.

### A six-bit instance

Write $[x;u,v]$ for $u$ on zero and $v$ on one. On $(a,b,c,d,e,a')$ take

$$
u=[d;e,\neg a'],\qquad v=[c;1,u],\qquad
g=[a;[b;v,u],[b;e,v]] .
$$

All six bits are essential. This diagram has seven query nodes counting $e$ and $\neg a'$ as queries. Its optimum is nine states with the two terminals. Identifying $a'=a$ reduces the number of input bits to five and **increases** the optimum to ten. Run `python3 -B minimum.py` for an independent exhaustive check using the [closed family criterion](../residuals/README.md#three-equal-minima). The search branches on an essential splitting site for each pending function, shares both children whenever possible and counts a function only on its first insertion. The size search starts at the number of essential bits plus two, since each such bit needs a query node and both terminals must occur.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PrimeTableSupremum
lake env python3 -B ../../tools/witness-rigidity/replay.py PrimeTableSupremumAudit
~~~

[Lean declaration audit](../../../../PrimeTableSupremumAudit.lean)
