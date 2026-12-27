# Two ways to pay for disagreement

Two laboratories report a public label and a vector of readings. A coupling of their experiments agrees whenever the public labels coincide. How often did it change the public label to achieve that?

Take two equiprobable observations on either side. The first lab reports $00,10$, the second $00,11$, with the public bit first. Pairing equal public bits costs one reading failure in two trials. Avoiding that failure requires swapping **both** public bits. A budget of one change and zero failures passes the separate tests for changes, failures and their sum. It fails the fourth test below.

## The four prices

Take arbitrary finite probability laws $p,q$. For a pair of outcomes define two indicators

* $O$ records **different** public labels.
* $I$ records **equal** public labels and an error. The error can be any relation on the pair of outcomes.

One coupling satisfies $E O\le r$ and $E I\le s$ if and only if **each** of the following scalar bounds can be achieved by a coupling of its own.

| Price | Limit |
|---|---:|
| $O$ | $r$ |
| $I$ | $s$ |
| $O+I$ | $r+s$ |
| $O+2I$ | $r+2s$ |

[Theorem four](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RectangleLawFour.lean) proves this for all real budgets. The four prices are irredundant. In the following controls each word has equal weight and budgets count trials.

| First | Second | Changes allowed | Failures allowed | Only failed price |
|---|---|---:|---:|---|
| 00 | 10 | 0 | 1 | $O$ |
| 00, 00 | 00, 01 | 2 | 0 | $I$ |
| 00, 10 | 01, 11 | 0 | 1 | $O+I$ |
| 00, 10 | 00, 11 | 1 | 0 | $O+2I$ |

## A formula from the two histograms

Let the error mean that the reading vectors differ. Write $p_{ci},q_{ci}$ for the masses of public label $c$ and reading $i$, and $p_c,q_c$ for the public marginals. Define

$$
P_c=\sum_i\max(p_{ci},q_{ci}),\qquad
L_c=\sum_i|p_{ci}-q_{ci}|=2P_c-p_c-q_c.
$$

For nonnegative budgets the complete criterion is

$$
\operatorname{TV}(p_C,q_C)\le r,\qquad
P_c\le1+s\quad(\text{all }c),\qquad
\operatorname{TV}(p_{C,i},q_{C,i})\le r+s,\qquad
L_c\le r+2s\quad(\text{all }c).
$$

Here the second total variation compares the two **joint** histograms. TV is half the sum of absolute differences. These are simultaneous inequalities. The local bounds need not individually equal the four scalar minima. Once the histograms are given, one pass over their union of keys suffices if entries for each public label are grouped. An infinite catalogue of tests can serve as the reading vector because only finitely many vectors occur. Constructing those vectors may itself be expensive.

For mandatory agreement inside each class, feasibility without a public budget is exactly $P_c\le1$ for every $c$. If feasible, the least probability of changing the public label is

$$
\max\left(\operatorname{TV}(p_{C,i},q_{C,i}),\ \max_c L_c\right).
$$

The public TV is dominated by the joint TV. For agreement on **every** pair of positive mass, even across public labels, the two reading laws must coincide. See [frontier](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RectangleLawFrontier.lean), [variation_eq](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RectangleLawVariation.lean), [hard and sure_iff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RectangleLawAgreement.lean).

## Why four prices suffice

For a bad relation $B$, a cut consists of sets $A,D$ with $A\times D^c\subseteq B$. The defect of the cut is $p(A)-q(D)$. [Finite Strassen with defect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RectangleLawFlux.lean) says there is a coupling with mass at most $t$ in $B$ exactly when every cut has defect at most $t$. The proof integrates threshold cuts of bounded potentials, then uses [finite joint duality](../../../couplings). In the two-budget problem the first three prices give ordinary cuts. The fourth gives, in each class $c$, a cut condition on the **unnormalized** restrictions. Every error cut must have defect at most $(r+2s+p_c-q_c)/2$. To see necessity, charge twice the two cut indicators in that class and charge one everywhere else.

For sufficiency consider dual functions $a,b$ with $a(x)-b(y)\le lO(x,y)+kI(x,y)$ for any $l,k\ge0$. The target bound is $E_p a-E_q b\le lr+ks$. Shift by the minimum of $b$ and clip to $[0,m]$ with $m$ the maximum remaining gap. A nonpositive gap is immediate.

1. For $m\le l$, if $m\le k$ pay the entire range at price $O+I$. Otherwise give each class the baseline $\max(0,\max_{x\text{ in class}}a(x)-k)$, taking zero on an empty class. The baseline uses only $O$ and has range at most $m-k$. After subtracting it the remaining gap costs at most $k(O+I)$.
2. For $m>l$, both extremes occur in one class, and $m\le k$. Outside that class $a\le l$ and $b\ge m-l$. If $m\le 2l$, remove the middle interval $[m-l,l]$ at price $O+I$. The remaining two ends have length $m-l$ each. They are bounded by the local cut condition with coefficient $m-l$.
3. For $m>2l$, remove $[l,m-l]$. This interval contributes a positive gap only on interior errors, so pay its length using $I$. Both remaining ends have length $l$ and the local cut condition applies again.

The ends estimate fills both potentials outside the exceptional class with their common midpoint. This increases the dual objective and reduces its bound to threshold cuts inside that class. In each case the combined charge is at most $lr+ks$. Joint duality now supplies one coupling. This also proves an exact criterion with no optimization over couplings, [fits_iff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RectangleLawExact.lean).

## Comparison and checks

[Koperberg](https://arxiv.org/abs/2202.02092) gives the finite matching and Strassen correspondence with defect. [Völlering](https://arxiv.org/abs/1608.01511) studies coupling processes to maximize agreement through each successive prefix. Those prefix defects here would be $O$ and $O+I$. Pricing the second error separately permits an incentive to change the first label, and the extra direction $(1,2)$ becomes necessary. No claim of priority or unrestricted computational lower bound is intended.

Run `python3 -B check.py` here. For two public classes and all interior relations on up to four equally weighted points per side, the checker enumerates all permutations. It calculates the four minima and verifies that every lower corner of the resulting region is attained by a permutation. For pairs of histograms on three public labels and two readings, through five atoms per side, it instead uses the four histogram bounds. It checks 153,472 relation instances and 41,727 histogram pairs. The smallest failures of individual tests are printed.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.RectangleLawAgreement
lake env python3 -B ../../tools/witness-rigidity/replay.py RectangleLawAudit
```
