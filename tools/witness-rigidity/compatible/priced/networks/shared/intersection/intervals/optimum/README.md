# Exact size of a disjoint sum of products for Tribes

Let $m\ge0$ and $s\ge2$ be integers. Group $ms$ distinct bits into $m$ blocks of size $s$. Accept if at least one block is all ones. What is the smallest number of pairwise disjoint Boolean subcubes whose union consists of exactly the accepting inputs?

For fixed $s$, form two sequences with the same recurrence
\[
 t_{j+2}=t_{j+1}+s\,t_j.
\]
Use the sequence $L$ starting at $(2,1)$ for **odd** $m$, and the sequence $E$ starting at $(0,s+1)$ for **even** $m$. The minimum is respectively $L_m$ or $E_m$. Select one sequence for the entire calculation.

| Blocks | Minimum | $s=3$ | $s=10$ |
|---:|---|---:|---:|
| 1 | $1$ | 1 | 1 |
| 2 | $s+1$ | 4 | 11 |
| 3 | $3s+1$ | 10 | 31 |
| 4 | $2s^2+3s+1$ | 28 | 231 |
| 5 | $5s^2+5s+1$ | 61 | 551 |
| 6 | $3s^3+7s^2+5s+1$ | 160 | 3,751 |

For $s=2$ both parity choices give $2^m-1$. The hypothesis $s\ge2$ matters. At $s=1$ the first true bit gives $m$ terms, also necessary by the singleton inputs. At $m=3$ the displayed recurrence would give four.

## Reduction to weighted intervals

By the [section theorem](../), it suffices to partition the nonzero strings of length $m$ into words over $0,1,{*}$, charging $s^b$ for a word with $b$ forced zeros. Every word has a number $c$ of free positions, or stars. The construction below attains the optimum by enforcing
\[
  c=b \quad(m\text{ odd}), \qquad |c-b|=1 \quad(m\text{ even}).
\]

## A signed lower bound

Assign a point with $d$ zeros weight $w_d$, where
\[
 w_0=1,\quad w_1=s-s^2,\quad w_{d+2}=s w_d-w_{d+1}.
\]
Let $M(b,c)$ be the sum of point weights in a word with $b$ zeros and $c$ stars. Splitting one star gives
\[
 M(b,0)=w_b,\qquad M(b,c+1)=M(b,c)+M(b+1,c).
\]
Consequently $M(b+1,c+1)=sM(b,c)$ by induction. A star paired with a zero contributes exactly one factor of the price.

**Bound on every word.** We have $M(b,c)\le s^b$. Cancel all matched pairs. For $c=0$, $w_2=s^2$ and $w_3=-s^3$, and the recurrence gives $|w_d|\le s^d$ from $d=2$ onwards because $2s^{d+1}\le s^{d+2}$. The first two weights satisfy the one-sided bound directly. For $b=0$, the sequence $M(0,c)$ follows the positive recurrence at the top of the page. It alternates $1,-1$ at $s=2$. For $s\ge3$ its terms at indices one and two are $1+s-s^2$ and $1+2s-s^2$, both nonpositive, and all later terms remain nonpositive.

**Odd case.** Equality holds when $b=c$. Sum the signed weights over the nonzero strings to get a lower bound for any partition. A partition into balanced words attains it.

**Even case.** Give the same point weight $w_{d+1}/s$ instead. Equivalently append a zero and divide by $s$. The upper bound per word is unchanged and equality now holds at $c=b+1$ or $b=c+1$, using $w_0=1$ and $w_2=s^2$. The formal proof multiplies through by $s$.

For either choice, put $r=0$ in the odd case and $r=1$ in the even case. The total on nonzero strings before division is $M(r,m)-w_{m+r}$. To evaluate this quantity at the required parity, use
\[
 H_r(j)=M(r,j)+(-1)^{j+r}w_{j+r}.
\]
Both summands obey the positive recurrence above. The initial pairs for $H_0,H_1$ are $(2,1)$ and $(0,s(s+1))$ respectively. Since $m+r$ is odd, this gives exactly the claimed lower bound after removing the scale $s^r$.

## Attainment

The odd construction is the inductive proof of Theorem 2.1 of [Biró, Howard, Keller, Trotter and Young, *Interval partitions and Stanley depth*](https://posets.tcs.uj.edu.pl/archive/attachements/Papers/121-IntervalPartitionsStanleyDepth.pdf). We track the difference $c-b$ of each selected interval. Start with two partitions of the full one-bit cube, $A=\{{*}\}$ and $B=\{0,1\}$. Append two coordinates at a time, using juxtaposition for concatenation with each old word.
\[
 A' = A\,{*}0 \ \cup\ B\,{*}1,\qquad
 B' = A\,10 \ \cup\ B\,0{*}\ \cup\ B\,11.
\]
Each remains a partition of the full cube. The differences in $A$ belong to $\{0,1\}$ and those in $B$ to $\{0,-1\}$. Exactly one selected word has difference zero on any nonzero input. Neither does on the zero input. The four suffix cases preserve these properties. Keep just the balanced words. For even dimension do this one dimension higher, set the extra bit to zero, discard incompatible words and remove the last position. Each surviving difference changes by one in absolute value.

The connection with [disjoint sums of products](https://arxiv.org/abs/1204.5306) concerns term count. The interval construction is due to the cited authors. The additional steps here are the exact cost reduction through independent sections, the two signed weights and the resulting price formula. We make no priority claim.

## What survives sharing?

If each player controls **one bit**, any local acceptance set is empty, both bits or a specified bit. Thus nonempty boxes are exactly subcubes. If instead each player controls an entire row of $m$ bits, the [shared-input bounds](../) apply with this exact price formula as the upper bound at $s=k$ and the lower bound at $s=\lfloor k/m\rfloor\ge2$. The construction uses a sum of products. An unrestricted circuit can compute each AND once and OR the results. The term lower bound does not apply to that circuit.

## Verification

The [Lean modules](../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use two prefixes.

| Modules | Results |
|---|---|
| CubePriceSequence, Bound, Split, Sum | Signed weights, bound per word, additivity and integration |
| CubePriceOptimal, Shift | Minimum criteria and exact prices at 3, 4 and 5 |
| BalancedCoverBalance, Step, Induction, Odd, Merge | Formalization of the inductive interval construction |
| BalancedCoverEven, Sequence, Formula, Tribes | Even slice, recurrence, exact count and shared-input bounds |

[Independent finite checks](../../../balanced.py) enumerate the constructed intervals through 13 blocks, compare point sums against the recurrence at seven prices, and check every possible pair of zero and star counts. An exhaustive partition comparison through four outer bits includes the unit-price counterexample.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverTribes
lake env python3 -B ../../tools/witness-rigidity/replay.py CubePriceAudit BalancedCoverAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/balanced.py
```
