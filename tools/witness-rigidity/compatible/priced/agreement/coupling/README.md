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

## The v13 neutrality requirements

At one fixed parameter, scale and target coordinate $j$, let $p$ and $q$ be the two laws conditioned on opposite target bits. Both conditioning events must have positive mass. Use the actual public input for $c$. The signature is the entire function sending each declared neutral primitive of the full public syntax to its Boolean value. No finiteness of the syntax or assumption that the ensemble's support flag recognizes positive mass is needed.

[The catalogue](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointCatalogue.lean) contains five kinds of demands. The conclusions here are exact for the margins and **all** demands of kinds `same` and `full`. The two buffer and gauge mechanisms, comprising `buffer`, `left` and `right`, impose additional constraints.

* [Guarded neutrality](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointGuard.lean) quantifies over every relation implying public equality. Taking equality itself and all the primitives yields exactly zero interior error. Conversely zero error gives all the guarded demands.
* [The budget formula](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointCost.lean) measures the union of errors on a pair. It does not sum individual failure probabilities. The added change budget is a diagnostic parameter. D.48 does not impose this budget.
* [Feasibility](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointSubcatalogue.lean) for the guarded demands is equivalent to $P_c\le1$ for every $c$. When Definition 7.4 requires agreement throughout the support, the correct criterion for the neutral demands is equality of the signature laws. Checking each primitive separately would lose correlations.
* [Rigidity](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointRigidity.lean) says that two positive-mass worlds with the same public input have the same target bit. This holds **if and only if** the least probability of changing public input over all phase couplings is one. One direction uses disjointness. In the other direction, a shared public input with positive mass on both sides gets positive matched mass even in the independent coupling.
* In that regime the guarded tests pass vacuously. With D.31 neutrality and complete public observability **every** phase coupling disagrees on the signature with probability one. [The proof](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointEscape.lean) and [the original impossibility theorem](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13NeutralSyntaxCouplingObstruction.lean) are checked together. The original D.8, D.31, D.48, Definition 7.4 and observability obligations remain incompatible. A change to guarded agreement alone would change the target.

The control `python3 -B neutral.py` enumerates 62,577 pairs of phase histograms through four equiprobable atoms on each side, with two public inputs and four readings. Of these, 308 have both rigidity and complete public observability on the sampled support. A separate example uses neutral vectors $00,11$ on one side and $01,10$ on the other. The one-bit laws all match and the full vectors never match. These controls test the neutral subcatalogue in isolation.

From the Lean project directory run

```sh
lake build Mettapedia.Computability.PNP.PNPv13JointRigidity
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/agreement/coupling/replay_neutral.py
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

## How much of the actual catalogue can sorting handle?

Fix independent total orders on the two positive phase supports. A comparison is safe if every passing input plan remains passing in the sorted plan with the same marginals. Here the guarantee ranges over **all weights** on the given supports, including smaller supports. Feasibility at the actual phase masses is a separate condition.

[The largest individual class](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointOrdered.lean) for these orders consists exactly of the catalogue items passing the [three-atom test](../threshold) on their centered loss. For this class the existence of a single coupling is equivalent to separate feasibility of each item once both phases are defined. This includes arbitrary collections of items, even infinite ones.

There are two ways to cover a whole catalogue. Check the criterion directly on every demand, or [bundle the neutrality requirements](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointBundle.lean) into one forbidden-pair relation. In the second case that relation must be safe. Each remaining demand must either be safe or already follow from the bundled requirement and the phase marginals. This can help even on three labels. When public inputs are identical and signatures identify the three labels in increasing order, equality of signatures is closed under meet and join. Excluding just the single disagreement $(1,2)$ on labels $0,1,2$ fails that closure, as the legal inputs $(0,2),(1,0)$ sort to $(0,0),(1,2)$.

[The full record theorem](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointReduce.lean) uses either form of coverage separately at each coordinate. Given coverage and the prescribed nonnegative leakage bound, existence of the D.48 record with the selected coherence requirement is equivalent to defined phases, the appropriate neutral histogram criterion above and individual feasibility of every comparison. The proof constructs a single coupling at each coordinate and uses the existing faithful record equivalence.

### Five kinds of comparisons

* For both kinds of neutral exclusion test closure of the allowed pairs under meet and join, on the positive supports only.
* For [buffers](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointBuffer.lean), test the mismatch under the actual pair of prefix conditions. With leakage bound $b=0$ this is a forbidden-pair test. For $1<\exp b<2$ use the same local sorting criterion as for conditional mismatch at most $1/2$, because the condition is rectangular. If $\exp b\ge2$ sorting always preserves the budget. The actual probability limit stays $\exp b-1$ throughout.
* For [gauge fairness](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointFair.lean) let $U,V$ be the two live prefix events. The empty gauge set always passes. For nonempty $J$ the entire left family of tests, over all assignments and both signs, is safe precisely when $V$ is constant, or both of the following hold. The values of the gauges in $J$ are constant on $U$, and no pair in $U\times V$ is comparable with any pair in $U^c\times V^c$. Interchange sides for the right family. The equality criterion is unchanged if one insists on a single initial plan meeting both signs.

### A limit of direct sorting

[Full or null](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointDichotomy.lean). Take a **valid** coupling, nonempty $J$ unsupported by both prefixes, and a positive probability of $U\times V$. Sorting is universally safe for every gauge assignment on both sides **if and only if** both prefix events contain their entire positive phase support. Indeed if $V$ varies, the left test forces the gauges on $U$ to be constant. An assignment of probability one would have to be bounded by $2^{-|J|}<1$ on this positive event. The right test gives the other implication. Thus under direct safety the conditioning probability is always zero or one.

This limits the method. A perfectly valid conditional equality can hold at probability $2/3$ and fail after sorting. On three equally likely labels use the whole left side and the first two right labels as prefix events. The left gauge is $0,0,1$ and the right gauge $0,1,0$. The permutation $0,2,1$ of the right labels makes each gauge fair on the event. The increasing permutation makes the left gauge constantly zero there. This is a control for the gauge clause in isolation.

Run `python3 -B ordered.py` here. Of 4,096 pairs of masks and binary labelings, 1,504 pass direct safety. Among those, testing every positive-marginal joint histogram of total size three through six on the grid (1,413 histograms) gives 1,486,492 fair instances. Exactly 1,980 have full conditioning and the rest have null conditioning. The price test checks both signs independently. The histogram census is external to Lean.

From the Lean project directory the updated bridge, including the original impossibility theorem, runs with

```sh
lake build Mettapedia.Computability.PNP.PNPv13JointDichotomy
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/agreement/coupling/replay_neutral.py
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

## Sort only the observations

A proper conditioning event can work if the order is applied **before** restoring the hidden information. Let $i,j$ be observations of the two phases. Fix a [resampling kernel](../refinement) in every cell with the prescribed one-sided conditional laws. A view keeps a test if projecting any passing coupling and lifting the resulting table still passes it. This is automatic for prices visible up to separate unary terms. The finite moment certificate in the resampling theory also allows one-sided slack.

[View.reduce](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointObserved.lean) assumes that all lifted plans meet the gauge equalities and that the view keeps the bundled neutral demand and every legal buffer demand. Then the full catalogue is feasible exactly when a single observed table, with the two observed marginals, meets just those neutral and buffer demands at the cell-averaged prices. This equivalence uses no order. The neutral demand includes Definition 7.4 precisely when requested. Individual guarded demands follow from the bundled one, so even an arbitrary relation on fine worlds in D.50 needs no separate observation.

If these averaged prices pass the three-point test for one pair of orders, the remaining demands can be checked **separately**. [View.sorted and observed_record](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointLifted.lean) lift the sorted plan and reconstruct the actual record across the scales. Views and orders may vary with the target. Existence of suitable views is an assumption.

### Which gauges survive?

On the left use $a(x)=1_U(x)(1_{g_J=γ}(x)-2^{-|J|})$. On the right let $V$ be the opposite public-prefix event.

* If the opposite observation reads $V$ and its probability is strictly between zero and one, the left equality on every lifted plan holds exactly when $a$ is centered in each left class. The same applies with the roles reversed. No conditional independence of hidden variables is needed. See [left_robust](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointCentered.lean) and [right_robust](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointConceal.lean).
* With independent hidden draws the opposite prefix may itself depend on hidden data. The exact test for all observed couplings is that $E[a]P(V)=0$ and at least one of $E[a∣i]$ and $P(V∣j)$ is constant. Thus centering on the charged side still suffices. See [product_test and independent](../../../../../../lean/mettapedia/Computability/PNP/PNPv13JointResample.lean).

Take two equally likely public labels with a fair hidden bit in each. Require equal public labels and condition on label zero on both sides. A sorted public coupling followed by equal or opposite hidden bits passes the two fair tests on a half-mass event. The earlier full-or-null theorem precludes direct universal safety for that event. If the opposite event instead selects the first hidden bit value in class zero, equal hidden draws bias the left bit. Independent draws retain fairness there.

Run `python3 -B resample.py` here for the finite controls. Of 4,096 tests with independent restoration, 966 are robust and 170 of these use a nonempty opposite window with constant conditional frequency despite failure of left centering. The readable proper case checks 8,192 combinations with correlated hidden draws. The two extreme public couplings suffice by linearity. These are controls of the gauge clauses. They make no rigidity assumption about messages.

The update builds with `lake build Mettapedia.Computability.PNP.PNPv13JointLifted`. The bridge and combined audit commands above include these results.

## The concrete D.48 problem has an exact support criterion

The [D.48 record](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13FaithfulM4Spec.lean) asks for legality in its buffer clause. Its unsupported-gauge clause ranges over **every** pair of prefixes. In the [concrete scaffold](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/V13FaithfulM4ConcreteObject.lean) the recorded observations and the charged support are separate fields. They are reconciled on legal prefixes.

**The original concrete scaffold admits no D.48 record.** This already fails at each size and every coordinate, independently of the leakage bound and Definition 7.4. A prefix can read a raw gauge bit yet report empty support. It is consistent with a positive-mass world in the left phase. Couple that world with any right world to which it sends positive mass. Use the actual public labels and the blank right prefix. The paired event is live. The left bit has a specified value with conditional probability one, while D.48 demands one half. See [the general revelation lemma](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointReveal.lean) and [the concrete obstruction](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointNecessity.lean).

### Exactly how much needs to change?

Keep the scaffold, replace its support function by $s$ and charge its cardinality. Assume the blank prefix has empty support. The following are equivalent.

1. Some D.48 record exists.
2. Every $s(u)$ contains every raw gauge location read in $u$.
3. D.48 is attainable with zero leakage and Definition 7.4 coherence.

The [least extensive correction](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointExact.lean) preserving all legal prefixes takes the union of the **reported** support and the **raw gauge observations**. Both the support and its charged size stay unchanged on legal prefixes. The original source definitions remain available. This theorem concerns a parameterized variant of the ensemble. It does not impose a new legality premise on D.48.

For sufficiency, sample the left phase, flip the target message bit and translate the gauge vector by any prescribed binary vector $δ$. Keep the neutral token, quotient and buffer fixed. This involution exchanges the two uniform phase laws. All neutral primitive readings and safe buffer outputs agree pointwise. On a paired prefix event, any simultaneous translation supported outside both charged sets preserves the event, even for an inconsistent support annotation that overcharges. It permutes all assignments of the free bits transitively. The proof uses the existing [invariant-event lemma](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/V13FaithfulM4AdaptiveGaugeProduct.lean) on the source event of the [graph coupling](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointGraph.lean). See [the joint orbit argument](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointOrbits.lean).

The correction leaves the two distinct lock completions for the same public input intact. [still_not_rigid](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointSupport.lean) transfers the D.8 obstruction for every support choice. The [joint D.31 and Definition 7.4 obstruction](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13NeutralSyntaxCouplingObstruction.lean) remains in the audit. No conclusion about unrestricted computation follows from these conditional laws.

### All possible hidden correlations on a live window

The following implication applies to arbitrary ensembles. Assume a prefix can be extended by a requested unread bit value while adding at most that location to the support. The extension must have exactly the corresponding consistency event. The corrected scaffold satisfies this [closure property](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointClosure.lean).

For an unsupported set $J$, reveal all its coordinates except one on each side by extending both prefixes. Apply just the singleton fairness test in each such window. The [binary table theorem](../cube) now implies the exact joint law. For $X,Y$ the two vectors on $J$, any window $C$ and assignments $a,b$,

$$
P(C,X=a,Y=b)=2^{-|J|}P(C,X⊕Y=a⊕b).
$$

Thus the two product marginals required in D.48 follow entirely from singleton tests, **provided the tests range over the extended prefixes**. The formula describes a potentially arbitrary distribution of disagreements within a window. Different windows must still come from the same coupling. [single_iff and Valid.pair_law](../../../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointConditional.lean) include zero-mass windows without dividing by zero. The stated closure condition and the singletons are both used. Separate fair bits at the initial prefix alone allow the two-bit vector supported on $00,11$.

### Checks

Run `python3 -B support.py` here. For one through four bits it enumerates all raw observation patterns, support annotations and paired raw windows with every fixed disagreement. At four bits 1,040 of 1,296 annotations fail, and the 38,416 live windows give 104,976 block assignments per side. A separate one-bit enumeration checks the full worlds with both translations and all 5,832 pairs of prefixed public events including the quotient, buffer and target phases. There are 196 live tests with an unread bit. These counts are independent of Lean.

From the Lean project directory run

```sh
lake build Mettapedia.Computability.PNP.PNPv13JointClosure
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/agreement/coupling/replay_neutral.py
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
