# How often does choice at every separate scale fail to fit together?

Independently mark each entry of a square acceptance table with probability $1/2$. Group the rows into pairs. Split the columns into equally sized groups. A rule chooses a marked column in every row.

* At the **fine scale**, the two rows in each pair must choose exactly the same column.
* At the **coarse scale**, all chosen columns must belong to one group.
* A **joint rule** must meet both demands at once.

On just four rows and columns, with groups of size two, **3,136 of the 65,536 tables** have rules at both separate scales and no joint rule. A growing family takes this probability to one. Even simultaneous checks of all small restrictions can miss the failure.

## One numerical consequence

Use 20,480 rows and columns, with 10,240 row pairs and 1,024 column groups of size 20. With probability greater than $1-2^{-36}$, all three statements hold on the same table.

1. Every individual scale admits a rule for the entire table.
2. Every restriction to at most **170 row pairs**, chosen even after seeing the table, admits a joint rule.
3. No joint rule works on the whole table.

The second statement applies to any 170 rows as well. A restriction to 340 rows is covered when they lie in at most 170 pairs. The bound is on the probability for an entire random table. No subsampling assumption about the restrictions is needed.

[The finite inequality](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RandomChoiceAmplified.lean) is proved in Lean. [An integer calculation](checks.py) evaluates its right hand side for these sizes with outward rounding. A separate [Lean-only numerical corollary](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RandomChoiceTypical.lean) gives probability at least $31/32$ for the same table dimensions and all restrictions to 32 pairs.

## Why this is graded choice

This is the [two-scale hierarchy](../hierarchical-choice) with row costs 1 within pairs and 2 across pairs, and column costs 2 within groups and 3 across groups. Only costs between distinct points matter. At threshold $a$ test that rows costing at most $a$ either keep their answer or pay at most $a$ to change it. Thresholds 1 and 2 give exactly the two demands. Lower or higher thresholds impose no further condition. With zero diagonal and distances divided by three, these are rational ultrametrics.

Let $a$ count row pairs, $b$ count column groups and $c$ count columns per group. A group **survives** a row pair when some column in that group is marked in both rows. Write

$$
p=(3/4)^c.
$$

This is the probability that a given group fails a given pair. Different pair-group cells in this smaller incidence table are independent. The group survives a set of pairs when it survives each pair, possibly via different columns. A joint answer on that set exists exactly when some group survives.

There is also a dual interpretation. Assign a rejecting row to each column. All columns of one group must receive rows from the same pair, since their cost is 2 and a change of rejecting rows must cost strictly less. Across groups any two rows are allowed. A set of pairs can contain the image of such a counterrule **if and only if** it defeats every column group. [The equivalence](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RandomChoiceSupport.lean) identifies the minimum number of row pairs in a negative certificate with a random hitting set size.

## Finite bounds

For $1\le k\le a$ the probability of an exception to the three conclusions, with $k$ replacing 170, is at most

$$
\binom ak \big(1-(1-p)^k\big)^b
+ \big(2a\,2^{-c}\big)^b
+ b(1-p)^a.
$$

* For a fixed $k$-set the first parenthesis raised to $b$ is the **exact** probability that no group survives. Any smaller failure extends to a $k$-set. Take a union bound. The simultaneous success of all restrictions implies fine-scale feasibility on the full table by choosing independently for each pair.
* In a fixed group, the probability of missing some row is at most $2a\,2^{-c}$. Different groups use disjoint entries. This bounds failure of the coarse-scale test.
* A particular group survives the full table with probability $(1-p)^a$. Sum over groups.

For the square family $a=t2^t$, $b=2^t$, $c=2t$, both dimensions are $2t2^t$. [An elementary estimate](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RandomChoiceSquare.lean) gives separate success and joint failure with probability at least $1-(3t+1)/2^t$ for $t\ge10$. For even $t\ge10$, requiring all restrictions to $2^{t/2}$ pairs to succeed costs at most an additional $2^{-2^t}$ in this bound. This second proof uses a union bound over lists of pairs.

## Size of the least obstruction

Let $M$ be the fewest pairs that support any counterrule, with $M=\infty$ when a joint rule exists. Fix $s\le a$ and $l\ge0$. The probability that all separate scales succeed, every restriction through $k$ pairs succeeds jointly and $k<M\le s+l$ is at least one minus

$$
a p^b+2a\,2^{-c}+b(1-p)^a
+\binom ak \big(1-(1-p)^k\big)^b
+\frac{b(1-p)^s}{l+1}.
$$

[The Lean theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RandomChoiceWindow.lean) uses any prescribed initial set of $s$ pairs. The expected number of surviving groups there is $b(1-p)^s$. Except with the last displayed probability there are at most $l$ survivors. On a table with no joint rule, one additional pair per survivor suffices to rule them all out.

### Asymptotic consequence of the finite inequality

The following limit argument is on paper. In the square family, with natural logarithms,

$$
\frac{M}{t(16/9)^t}\ \longrightarrow\ \log(9/8)
\quad\text{in probability}.
$$

Indeed $p=(9/16)^t$. Write $C=\log(9/8)$, so $bp=\exp(Ct)$. The first three errors vanish by the elementary estimate. Choose $s=\lceil Ct/p\rceil$ and $l=\lceil\sqrt t/p\rceil$. For large $t$, $s\le a$ and $b(1-p)^s\le b\exp(-ps)\le 1/p$. The last error is at most $1/\sqrt t$.

For $0<\epsilon<C$ take $k=\lfloor(C-\epsilon)t/p\rfloor$. Then $\log\binom ak\le k\log a=O(t^2/p)$, while $b(1-p)^k=\exp(\epsilon t+o(1))/p$ because $tp\to0$. The fourth error is bounded by the exponential of $\log\binom ak-b(1-p)^k$, hence tends to zero. This proves both tails.

## Context and checks

The incidence model is the classical Bernoulli random hitting set studied, for example, by [Arpino, Dmitriev and Grometto](https://drops.dagstuhl.de/storage/00lipics/lipics-vol317-approx-random2024/LIPIcs.APPROX-RANDOM.2024.30/LIPIcs.APPROX-RANDOM.2024.30.pdf). The estimates use independence, a first-moment bound and alteration. The point here is their interpretation as the exact support of a graded counterrule while all separate scales work. There is no computational hardness claim about finding a hitting set.

[The independent check](checks.py) enumerates legal maps directly from pairwise inequalities, exhausts the four-by-four tables and their 196,608 nonempty pair restrictions, and checks the numerical bound. [The audit](../../RandomChoiceAudit.lean) lists the Lean declarations. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceAmplified
lake env python3 -B ../../tools/witness-rigidity/replay.py RandomChoiceAudit
python3 -B ../../tools/witness-rigidity/compatible/random-choice/checks.py
```
