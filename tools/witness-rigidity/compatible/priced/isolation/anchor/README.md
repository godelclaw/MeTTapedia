# Balancing observations with shared coordinates

The [independent balancing theorem](../bands/README.md#balancing-loads-across-groups) permits a separate permutation of tests in each group. When groups overlap in the information they use, this freedom may destroy a required distinction. Here a group may depend on several sites. At each shared site its shift must agree with the shifts of all other groups using that site.

## Local translations

Let $P$ be a finite family of nonempty supports $S$ in a finite set of sites. Each has at most $b$ sites. Let $C$ be a finite abelian group of order $d$. For each $S$ let $L_S:C\to\mathbb N$ give test loads with total at most $W_S$. Write $M=\sum_S\sum_y L_S(y)$. Suppose
$$
\sum_S W_S\le n,\qquad \sum_{S\ni i}W_S\le u\quad\text{for each site }i.
$$

A choice $\sigma$ places a group element at each site. A rule $s_S(\sigma)\in C$ is local in the following sense. Adding $z$ to all sites of $S$ adds $z$ to $s_S$, and leaves $s_T$ unchanged whenever $S,T$ are disjoint. There is no condition on partially overlapping supports. For any integer $a$ with $a^2\ge d^3nbu$, some choice $\sigma$ simultaneously satisfies
$$
d\sum_S L_S(x+s_S(\sigma))\le M+a\qquad (x\in C).
$$
For fixed $d,b$ and $n\le Ku$, the additive error per label is $O(\sqrt K\,u)$. This is small on the scale $Ku$.

**Cancellation.** For a fixed $x$, center each term by taking $e_S=dL_S(x+s_S(\sigma))-\sum_y L_S(y)$. On disjoint supports the sum of $e_Se_T$ over all $\sigma$ is zero. Indeed shifting the sites of $S$ permutes the choices, fixes $e_T$ and gives zero after summing $e_S$ over the shift. On other pairs use $|e_S|\le dW_S$. Each support meets supports of total weight at most $bu$, including itself. The mean of $(\sum_S e_S)^2$ is at most $d^2nbu$. Sum over $x$ and take a minimizing choice of $\sigma$. Each square is bounded by the sum of squares.

## Shared digits and individual caps

Assign a type $\tau(i)\in\{1,\ldots,r\}$ to each site, injectively within each support. Take $C=(\mathbb Z/\ell)^r$. For each active type, read its shift from the unique site of that type in $S$. For an unused type read the shift from any site of $S$. This rule is local. For two supports sharing a site, translating by their respective shifts preserves equality in the digit of that site.

Each support supplies a table of tests with $t$ slots in each of the $d$ cells and at most $k$ objects per slot. Use the cell totals for $L_S$. After translating, independently permute the slots within each cell for each support. If
$$
M+a+dtk\le dtw,
$$
the sorting rule puts at most $w$ objects in each combined test. Within a support each test still occurs intact on the objects of that support. For a required separation across different supports, it suffices that every pair of local cells containing the two endpoints differ in the digit of some shared site. The translations then keep those endpoints in distinct cells, regardless of the slot permutations.

The theorem `Compatible.align` states this for directed pairs missing from the original observations. It assumes local tests covering every such direction from their own objects, the stated separation across supports, and the numerical inequalities. It gives a partial repair with at most $\ell^r t$ capped tests.

## Verification

* [ArrayAnchorPhase](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorPhase.lean) and [ArrayAnchorCovariance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorCovariance.lean) prove the cancellation and the bound on intersecting pairs.
* [ArrayAnchorEnergy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorEnergy.lean) and [ArrayAnchorTranslate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorTranslate.lean) give `simultaneous`, `translate` and `aligned`.
* [ArrayAnchorRoute](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorRoute.lean), [ArrayAnchorMerge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorMerge.lean) and [ArrayAnchorAlign](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorAlign.lean) verify the shared digits and the preservation of every required separation.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorAlign
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayAnchorAlignAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchor/offsets.py
~~~

[Declaration audit](../../../../ArrayAnchorAlignAudit.lean) · [Exhaustive control](offsets.py)

The control exhausts 1,497 assignments in three examples with 4, 9 and 8 cells. All 23 disjoint pairs have zero cross sum. Sixteen overlapping pairs have nonzero cross sum. The example with nine cells has maximum excess, scaled by nine, ranging from 28 through 109 as the shifts vary.

## Assigning the shared digits

Here is a class of tables for which the shared-digit requirement can be met exactly. Take $b$ a positive multiple of six, $\ell\ge b^2+b$, and $t$ slots in each cell of $C=(\mathbb Z/\ell)^r$. Let $w$ be any integer with
$$
w\ell^h\le t\ell^r b^{2(h-1)}\qquad (h=1,2,3).
$$

A support uses a set $D$ of $h$ distinct types with $1\le h\le b$. Levels are indexed by $0\le i<b$. A required separation across different supports goes from $D$ at level $i$ to a strict superset $E$ at level $j\le i$. Set
$$
a_h=(h-1)b/3,\quad Q_h(i)=(i-a_h)_+^2,\quad M_i=b(i-b/2)_+.
$$
One can reserve $w(Q_h(i)-Q_h(i-1))$ distinct positions per level, disjoint across levels of a support, and a further whole cell for each support. The cells used at either end of every required separation differ on a type in $D$.

### Construction

Let $B_D(s)$ consist of the cells whose digits on $D$ are all strictly below $s$, using representatives from $0$ through $\ell-1$. Its size is $\ell^{r-h}s^h$ for $0\le s\le\ell$. Use the following cells for level $i$.

| Active types | Permitted cells |
|---|---|
| 1 | $B_D((i+1)^2)\setminus B_D(i^2)$ |
| 2 | $B_D(i^2)\setminus B_D(M_i)$ |
| 3 | $B_D(M_i)$ |
| More than 3 | None required |

The further cell has every digit equal to $b^2+h-1$. All ordinary positions use digits below $b^2$ on the active types. The difference of two nested sets of active types changes the further cell on every shared type. For ordinary positions, one active type requires a digit at least $i^2$, two require all active digits below $i^2$ with at least one at least $M_i$, and three require all below $M_i$. Both thresholds increase weakly with $i$ and $M_i\le i^2$. These conditions prove the separation.

For one type the levels are already disjoint and their sizes suffice by direct subtraction. For two or three types allocate in increasing order of $i$, avoiding all previously used positions. At most $wQ_h(i)$ are needed cumulatively. Enough are eligible at this step alone by
$$
i^4-M_i^2\ge b^2Q_2(i),\qquad M_i^3\ge b^4Q_3(i).
$$
For the first inequality put $v=(i-b/3)_+$. Then $4(i-b/2)_+\le3v$ and $5bv\le4i^2$. For the second write $b=6p$ and, when $i\ge4p$, put $z=i-4p$. It suffices that $(z+p)^3-6pz^2=(z-p)^3+2p^3\ge0$. This proof uses only integer inequalities.

### Checking the digit sets

* [ArrayAnchorSquares](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorSquares.lean), [ArrayAnchorBox](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorBox.lean) and [ArrayAnchorAllowed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorAllowed.lean) prove both capacity inequalities and count the cells.
* [ArrayAnchorSeparate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorSeparate.lean) proves the distinction on a shared digit.
* [ArrayAnchorReserve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorReserve.lean), [ArrayAnchorPack](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorPack.lean) and [ArrayAnchorEscape](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorEscape.lean) give simultaneous allocation `masks` and separation `permits_apart`, including the further cell.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorEscape
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayAnchorEscapeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchor/digits.py
~~~

[Declaration audit](../../../../ArrayAnchorEscapeAudit.lean) · [Enumeration](digits.py)

The control tests 30,300 thresholds and allocates 133,488 positions across seven supports on 74,088 cells. It checks all 252 ordered level and support comparisons on the entire permitted sets. Removing the inner exclusion for two active types admits a collision at $b=6,i=j=5$ on the all-zero cell.

## Cost of a local table

Use the shared digits above. A single support with $h$ active types has $N$ objects. Each has an integer rank $z$ with $0\le z<s^2$. Suppose distinct ranks are guaranteed at the endpoints of every missing direction within this support. Use positive parameters $w,k,s$ satisfying
$$
N+k\le wk,\qquad 2(N+sk)\le tk.
$$
With $a_h=(h-1)b/3$, set
$$
i(z)=\max\{0,b-1-\lfloor z/(2bw)\rfloor\},\qquad
p(z)=(i(z)-a_h-1)_+.
$$
There is a table repairing all these directions with at most $k$ objects per position. Its total incidence count $L$ satisfies
$$
bL+\sum_z p(z)\le 2bN,
$$
where the sum counts one summand per object, with multiplicity. Each position containing an object of rank $z$ is either ordinary for level $i(z)$ or lies in the further cell. Every test uses only objects in this support, so it also separates its members from any target outside.

### Construction and cost

Each positive level $i$ has at most $2bw$ possible ranks. Take the $2wp$ most frequent ranks at that level, including empty ranks when necessary. These cover at least $p/b$ of its objects by averaging. Give each selected rank its own tests in chunks of size at most $k$. When $p>0$, the number of positions needed is at most
$$
2wp + 1 + N/k \le w(2p+1)= w(Q_h(i)-Q_h(i-1)).
$$
If $p=0$, including at level zero, select nothing. All remaining objects use their two base-$s$ digits in the further cell, with separate sets of positions for the digits. Splitting each digit value into chunks again requires at most $2(N/k+s)$ positions. The ordinary and further positions are disjoint. A single incidence therefore suffices on the selected objects, and the total cost follows. The useful pointwise bound on the discount is
$$
2wb \le 2wp(z)+2wa_h+4w+\lfloor z/b\rfloor.
$$

### Verification of the local tables

* [ArrayAnchorScore](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorScore.lean), [ArrayAnchorSelect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorSelect.lean) and [ArrayAnchorLevel](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorLevel.lean) prove the discount bound and the selection guarantee.
* [ArrayAnchorPlace](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorPlace.lean) and [ArrayAnchorEmbed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorEmbed.lean) place tests into specified positions and join disjoint placements.
* [ArrayAnchorChoose](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorChoose.lean), [ArrayAnchorRemainder](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorRemainder.lean) and [ArrayAnchorPanel](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorPanel.lean) give `combined` for the entire table.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorPanel
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayAnchorPanelAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchor/selection.py
~~~

[Declaration audit](../../../../ArrayAnchorPanelAudit.lean) · [Construction control](selection.py)

The control constructs 198 local tables. The 2,732 singly assigned and 21,028 doubly assigned objects give 1,363,290 ordered differences checked directly on their codes. The peak load is 8 at a local cap of 8.

## A theorem from two incidence moments

Let $G$ index at most $n$ objects. Each has a support $Z_i$ of one through $b$ sites and an integer rank $0\le z_i<s^2$. Each site occurs at most $u$ times. For every directed pair $i,j$ missing from the original observations within $G$, assume $Z_i\subseteq Z_j$ and $z_i<z_j$. The supports can repeat.

Take $K=b^2w$, $Ku/2\le n\le Ku$, with $n,u>0$. Assume the following inequalities hold for the same integer $d$.
$$
\sum_{i\in G}(|Z_i|-1)+n\le du,\qquad
\sum_{i\in G}z_i+dn\le K^2u.
$$
Use $r=b^3$ types and $D=\ell^r$ cells. In addition to the earlier requirements on $b,\ell,t,w$ take $s,k>0$ with
$$
u+k\le wk,\quad 2(u+sk)\le tk,\quad
a^2\ge 4D^3nbu,\quad (b+2)Ku\le bM,\quad M+a+Dtk\le Dtu .
$$
Then some $H\subseteq G$ with $b|G\setminus H|\le |G|$ admits at most $Dt$ tests of size at most $u$ repairing **every** missing direction from $H$, including those to objects outside $H$.

**Proof.** Average over all assignments of the $r$ types to sites. Any particular pair of different sites agrees with frequency $1/r$. Each object has at most $b^2$ pairs to check. Discarding all objects with a repeated type therefore costs at most $|G|/b$ for some assignment. Group the remaining objects by their exact supports. Each group has at most $u$ objects since its support is nonempty. Use one local table per group. Strictly nested supports have strictly nested sets of types, and increasing ranks have weakly decreasing levels. This is just the direction required by the digit construction.

Write $L$ for the sum of the table loads. By the pointwise discount inequality and the two moments,
$$
L\le n+(du-n)/3+(K^2u-dn)/(2K)+2n/b.
$$
Put $Q=n/(Ku)$ and $x=d/K$. The assumptions imply $1/2\le Q\le1$ and $Q\le x\le1/Q$. Thus
$$
Q+(x-Q)/3+(1-Qx)/2\le1 .
$$
Indeed the expression is affine in $x$. Its shortfall at $x=Q$ is $(1-Q)^2/2$ and at $x=1/Q$ it is $(1-Q)(2Q-1)/(3Q)$. Consequently $L\le(1+2/b)Ku\le M$. Bound each group weight by twice its population and each site's incident weight by $2u$. The local translation theorem and the individual cap condition now apply.

The coefficient $1/3$ on additional sites is sharp for this scalar inequality. At $Q=1/2,x=2$ the rank term vanishes and any larger coefficient exceeds the budget. This statement concerns the estimate alone.

### Checking the two moments

* [ArrayAnchorFiber](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorFiber.lean), [ArrayAnchorTables](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorTables.lean), [ArrayAnchorCoherent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorCoherent.lean) and [ArrayAnchorRepair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorRepair.lean) prove compatibility and the incidence criterion with assigned types.
* [ArrayAnchorTrade](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorTrade.lean) and [ArrayAnchorCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorCharge.lean) prove the scalar inequality and sum the discounts in integer arithmetic.
* [ArrayAnchorTypes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorTypes.lean), [ArrayAnchorThin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorThin.lean) and [ArrayAnchorMoment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorMoment.lean) give the choice of types and `Supports.moment`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorMoment
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayAnchorMomentAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchor/moments.py
~~~

[Declaration audit](../../../../ArrayAnchorMomentAudit.lean) · [Independent check](moments.py)

The control tests 856,956 integer moment instances, including 1,040 equalities and a separate failure outside the range. On 60 objects with unequal site frequencies, it tries all 62,417 assignments of three, five or nine types.

## The sharp uniform extension coefficient

**Theorem.** For every $\varepsilon>0$, all sufficiently large $m$ have the following property, uniformly over $n\ge2$ and $u>0$. Given $m$ tests on $n$ objects of size at most $u$ with distinct, pairwise intersecting columns, one can keep all the tests and add at most $(1+\varepsilon)\sqrt m$ tests of size at most $u$ so that every pair exhibits all four binary patterns. The [examples from chains](../upgrade/README.md#a-family-with-exact-square-root-extension-cost) rule out every coefficient below one for arbitrarily large $m$.

The proof concerns the cost of extending a given family. It allows arbitrary subsets as tests. It gives no running time guarantee for finding a minimum extension.

### Why use a shortest column?

Let $C_o$ be a shortest column and $d=|C_o|$. For each object $i$ take
$$
Z_i=C_o\cap C_i,\qquad z_i=|C_i|-d .
$$
Each support is nonempty and each site belongs to at most $u$ supports. A missing direction from $i$ to $j$ implies $C_i\subsetneq C_j$, hence $Z_i\subseteq Z_j$ and $z_i<z_j$. Summing incidences on the shortest column gives $\sum_i|Z_i|\le du$. Summing over the entire family gives $\sum_i z_i+dn\le mu$. These are exactly the two moments. The shortest column simultaneously provides a common set of sites and a baseline for every rank.

### Explicit finite form

For any positive multiple $b$ of six take
$$
r=b^3,\quad \ell=b^2+b,\quad D=\ell^r,\quad U=b^4D.
$$
For any integer $s\ge U^2$, put $K=Us$. If $m\le K^2$, at most $(1+29/b)K$ additional tests suffice.

1. Counting pairs gives $n\le Ku$. For $u<b$ the [superset count](../bands/README.md#a-uniform-coefficient-below-11) gives at most $n/u+u+2$ tests. For $2n\le Ku$ use the [two-digit bound](../upgrade/README.md#a-smaller-coefficient-by-pooling-remainders) of $2n/u+6s+1$, since $m\le K^2\le s^3$.
2. In the remaining range $d\le2K$ by $dn\le K^2u$. Omit objects of weight greater than $s^2$ and those with more than $b$ contacts. The first omission costs at most $su$ objects and the second at most $2Ku/b$. These omissions only decrease the two sums in the moment theorem with the original $n,d$.
3. Set $w=b^2Ds$, $t=(b+14)b^3s$, $k=\lfloor u/b\rfloor$, $a=bwu$ and $M=(b+2)bwu$. Then $b^2w=K$ and $Dt=K+14bw$. The inequalities in the moment theorem hold, including $4D^3nbu\le a^2$. The loss from repeated types is at most another $Ku/b$ objects. Since $bs\le K$, at most $4Ku/b$ objects have been omitted in all.
4. The retained objects take at most $Dt$ tests. Repair all omitted objects together in at most $8K/b+6s$ tests and add one blank. The resulting total is at most $K+29bw$.

For $m\ge U^6$, take $s=\lceil\sqrt m/U\rceil$. Then $s\ge U^2$ and $bK\le(b+1)\sqrt m$. The resulting coefficient is at most $1+35/b$. Taking $35/b\le\varepsilon$ proves the assertion. This threshold is very large. The simpler finite estimates remain useful at smaller scales.

### Checking the sharp upper bound

* [ArrayAnchorContacts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorContacts.lean), [ArrayAnchorTrim](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorTrim.lean) and [ArrayAnchorMain](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorMain.lean) obtain the two moments and control all exceptional tails.
* [ArrayAnchorCopies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorCopies.lean), [ArrayAnchorAllowance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorAllowance.lean) and [ArrayAnchorParameters](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorParameters.lean) verify the numerical conditions.
* [ArrayAnchorFinish](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorFinish.lean) and [ArrayAnchorComplete](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorComplete.lean) give `complete`, the finite form. [ArrayAnchorRound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorRound.lean) and [ArrayAnchorUpper](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayAnchorUpper.lean) give `upper` with a uniform threshold.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorUpper
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayAnchorUpperAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/anchor/completion.py
~~~

[Declaration audit](../../../../ArrayAnchorUpperAudit.lean) · [Independent check](completion.py)

The control tests twelve exact parameter choices at $s=U^2$, then checks 49,550 admissible families on two through four objects and all 26,284 missing directions. Using a largest column as the baseline and truncating negative ranks to zero violates the rank budget in 937 families.
