# Singleton intersections and local tests

We want a common satisfying assignment $d$ and a separate group of assignment bits for each edge of a graph. On a given input some edges are enabled. A single intersection on an enabled edge will certify the presence of a second satisfying assignment. The question is how often an arbitrary filter containing $d$ can miss such certificates.

## Settings and missed labels

Let $E$ be any finite set of labels. Give each label $r$ sites, so $n=r|E|$. A setting assigns one of three values to each site, designating membership in $A$, membership in $d$, or neither. Identify words with subsets. For a fixed column $F\subseteq 2^{[n]}$, put $B_F=\varnothing$ if $d\notin F$. Otherwise a label $e$ belongs to $B_F$ exactly when there is no $y\in F$ with $A\cap y$ consisting of a single site belonging to $e$. Any such $y$ differs from $d$.

For a uniform setting and every $U\subseteq E$,
$$
\Pr[U\subseteq B_F]\le (2/3)^{r|U|}.
$$
For the full column this is equality simultaneously for all $U$. A label is then missed precisely when none of its sites is in $A$.

### Disjoint pairs

Use the [Kaibel–Weltge argument](https://arxiv.org/abs/1307.3543) on the $r|U|$ tested sites. For nonempty $U$, take any two settings $(A,d),(A',d')$ counted by the event. Since $d'\in F$, the intersection $A\cap d'$ cannot be a singleton at a tested site. There is no requirement on singletons elsewhere.

For clarity, fix a tested coordinate. Drop it and cover the original family by two parts, one for each color. A part keeps every word of that color and every neutral word whose lift to that color is absent. Dropping is injective on each part. Every neutral word belongs to at least one part since the two colored lifts together would give a forbidden singleton. Inside a part no cross can meet at the dropped site, so the remaining restrictions survive. Iteration gives at most $2^{r|U|}3^{n-r|U|}$ settings. [CSLib Frontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Communication/Nondeterministic/UniqueDisjointness.html) also formalizes unique disjointness. Here the subset of tested sites matters for combining costs.

### Simultaneous choice

At arbitrary nonnegative integer weights $w_e$, expansion over $U$ gives
$$
\sum_{(A,d)}\prod_{e\in B_F}(1+w_e)
\le \prod_{e\in E}(3^r+w_e2^r).
$$
Hence for any $K$ preassigned columns there is a **single setting** with fewer than $g$ misses per column if
$$
K(3^r+w2^r)^{|E|}<3^n(1+w)^g.
$$
This follows by summing the inequality over columns. One use is $m,L\ge1$, $|E|\le 2Lm$, $K\le 2^{2m}$. With $w=1$ it suffices to take
$$
r=2\lceil\log_2(4L)\rceil,\qquad g=4m.
$$
Indeed $(2/3)^r\le1/(4L)$ and $(1+1/(4L))^{2L}\le2$. Thus when $m$ is a fixed fraction of the label count the number of copies can be constant. The mask and center can be chosen after all columns, and **the missed labels can be different in every column**.

There is also a limitation with the groups fixed in advance. For any prescribed $g$ labels use all $2^{rg}$ columns fixing the bits in their groups. Every $d$ belongs to one of these columns. No word in that column can meet $A$ at any of the prescribed sites. This obstructs even a test permitting multiple hits inside those groups.

### Verification

* [TriggerParts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerParts.lean) and [TriggerAvoid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerAvoid.lean) prove the two-part count. [TriggerMasks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerMasks.lean) applies it to selected groups.
* [TriggerMoment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerMoment.lean) proves `weighted` and `room`. [TriggerCopies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerCopies.lean) gives `simultaneous`, and [TriggerObstruction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerObstruction.lean) proves the fixed-group limitation.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerObstruction
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerObstructionAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/triggers/census.py
~~~

[Declaration audit](../../../../TriggerObstructionAudit.lean) · [Independent check](census.py)

The control exhausts all columns and all settings for $(|E|,r)=(1,4),(2,2),(3,1),(4,1)$. It compares every subset bound, evaluates the weighted sum for weights $1,\ldots,|E|$, and records the largest counts with at least $g$ misses. For four singleton groups these maxima are $80,72,48,16$ out of 81, respectively for $g=1,2,3,4$.

## Exact directed intersections

There is a stronger way to compare filters. It applies to an arbitrary family $X$ of disjoint pairs $x=(A_x,D_x)$ on a ground set $I$ of size $n$. Define the profile
$$
P_X(x)=\{ A_x\cap D_y : y\in X,\ D_x\cap A_y=\varnothing\}.
$$
Each member is an exact intersection with a second word. The opposite intersection must be empty.

**Compression theorem.** There is an injection $f$ from $X$ to the ternary cube such that for every $x\in X$,
$$
A_{f(x)}\subseteq A_x,\qquad D_x\subseteq D_{f(x)},\qquad
2^{A_{f(x)}}\subseteq P_X(x).
$$
Here $2^S$ denotes the power set. Every subset of the new active sites can be prescribed as the entire forward intersection on the original word, even on sites that disappeared during compression. The second word may depend on the prescribed subset.

For comparison, [Girão and Snyder](https://arxiv.org/abs/1706.06994) bound disjoint pairs from two families when no cross intersection has size $t$. Taking $X$ to be those disjoint pairs gives the same numerical bound below. Here the allowed rows can be arbitrary, exclusion is tested in one direction only when the reverse is empty, and the conclusion supplies witnesses for individual rows. The [unique-disjointness count](#disjoint-pairs) is the singleton case.

### A witness recovered in reverse order

Choose any coordinate order. Represent the three possibilities at a site by $A,D,0$. At each step group words by the output prefix already written and the strict suffix of the **original** word. If the group contains a word with current letter $D$, keep the current letters. Otherwise write $0$ for $A$ and $D$ for $0$.

1. Within each group different current letters have different outputs. The output prefix together with the unread input suffix still identifies the original word. At the end this gives injectivity.
2. Within any one output prefix two original words cannot have $A$ opposite $D$ anywhere in that prefix, even when their unread suffixes differ. Output $A$ comes only from $A$, output $0$ from $0$ or $A$, and output $D$ from $D$ or $0$.
3. To realize $T\subseteq A_{f(x)}$, start with $y=x$ and work backwards. Just before site $i$ the outputs of $x,y$ still agree through $i$ and all later intersections are correct. If $i\notin T$, keep $y$ and use step 2. If $i\in T$, their common output $A$ guarantees a companion for the **current** $y$ with letter $D$, identical earlier output and identical later input. Switch to it. This adds exactly the requested hit and keeps the reverse empty.

### Exact extrema

Call a test $H$ on families of sets hereditary when passing it implies that every subfamily passes. The largest possible number of $x\in X$ with $H(P_X(x))$ is
$$
\sum_{S\subseteq I:\ H(2^S)}2^{n-|S|}.
$$
This is also the maximum size of a family all of whose rows pass. Indeed a qualifying row maps into a word whose entire power set passes. There are $2^{n-|S|}$ words with active set $S$. Take all such qualifying words for equality. Every profile lies in the power set of its own active set.

* For any collection of forbidden patterns, sum over $S$ containing no forbidden subset. A forbidden cross with a nonempty reverse is allowed.
* If each row may have at most $q$ **distinct** intersections of size $t$ in its profile, sum $\binom{n}{j}2^{n-j}$ over $j\le n$ with $\binom{j}{t}\le q$. For $q=0$ this gives the sum over $j<t$.
* For any real score increasing under inclusion of profiles, the minimum total for $m$ rows is the sum of the $m$ smallest scores of full power sets, counted with the above multiplicities. Compression bounds every total below by this sum. Choosing the $m$ cheapest rows gives the opposite inequality.

### All increasing events for a single column

Fix a column $F$. Apply the injection to the family of settings $x$ with $D_x\in F$ and extend it arbitrarily to a permutation of all settings. For each active output site the singleton profile witness gives a word of $F$ meeting $A_x$ at that site alone. Consequently
$$
B_F(x)\subseteq B_{\mathrm{full}}(f(x))
$$
for **every** $x$, including those outside the family. For a uniform setting every increasing real payoff of the missed labels has expectation at most its expectation on independent omissions of probability $(2/3)^r$ per label. In particular this holds for every upward-closed event. The full column itself attains all bounds.

Two qualifications matter. One cannot condition on $D_x\in F$. On one site with $F=\{\varnothing\}$ the conditional miss probability is one. Also the permutation can depend on the column. With the two singleton columns on one site, at least one of the two misses occurs for every setting, whereas the full column misses on only two of the three settings.

### Proof map and verification

* [TriggerLetter](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLetter.lean), [TriggerLift](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLift.lean) and [TriggerEmbeds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerEmbeds.lean) prove the forward and backward invariants, including both directions of the cross. [TriggerProfile](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerProfile.lean) proves `compression` and the full-cube identity.
* [TriggerVolume](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerVolume.lean), [TriggerExtremal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerExtremal.lean) and [TriggerSizes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerSizes.lean) prove `threshold`, `greatest`, `minimum`, `forbidden`, `distinct_patterns` and `avoid_size`.
* [TriggerDominance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerDominance.lean) proves `dominate`, `rising` and `payoff`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerDominance
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerDominanceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/triggers/profiles.py
~~~

[Declaration audit](../../../../TriggerDominanceAudit.lean) · [Independent check](profiles.py)

On two sites the control tries every family of disjoint pairs in both orders. On three sites it tries every column in all six orders. It checks injectivity and both support inclusions, and finds all 40,278 required patterns by direct enumeration of the original pairs. Two additional families separate an exact power set from one large intersection, and a directed hit from a hit with empty reverse.

## Certifying a terminal by extra zero observations

Consider an encoding $z=p(x)$ in which every physical bit is fixed, copied from one source site, or negated from one source site. Let $G$ be one of the [resistant graphs](../corners/README.md#retesting-with-free-parity-observations) with $v$ vertices, divisor $D$ and observation limit $H=\lfloor v/(4\,000\,000+128D^2)\rfloor$.

Each of $a$ deterministic programs may have its own additive promise on the physical input. The contributions $w_j$ at addresses $j$ lie in an abelian group. The promise prescribes the sum over addresses where the bit is one. Different programs may choose different groups, weights, targets and output interpretations. Programs have obligations only inside their own promises. Write $R(x,k)$ for the correctness of output $k$ on the encoding of $x$ for that particular program.

A **zero certificate** on an independent input $x$ with correct answer $k$ is a set $S$ of zero sites of $x$ such that
$$
\forall y,\quad R(y,k)\ \land\ (\forall i\in S,\ y_i=0)
\ \Longrightarrow\ y\text{ is independent}.
$$
Equivalently, $S$ hits the supports of all nonindependent words on which the same answer is correct. The certificate may depend on **both** $x$ and $k$. A decision determined by the output alone has certificates of size zero.

### Transfer

Suppose each correct answer on an independent input admits a certificate of size at most $g$. Suppose every promise has a reserve bound $h$ after substitution. Each independent input must have one terminating branch within its promise with at most $\lfloor v/95\rfloor$ distinct retested sites after substitution. Any branch that terminates within its promise must be correct there. If
$$
g+h\le H,\qquad
a\sum_{j=0}^g\binom vj\le 2^H,
$$
some branch has more than $2^{\lfloor v/D\rfloor}$ states.

On substitution the constant contribution is the sum at $p(0)$ and each new weight is the sum of the signed weights at all copies, with a minus for a negation. The range of attainable sums can only shrink up to translation. This preserves the sufficient conditions of at most $h+1$ sums or at most $2^h$ sums of exponent two. In particular arbitrary $h$ parity equations on the physical bits qualify.

For each choice of $S$ append the number of active sites in $S$ to the sum and set its target to zero. This increases the reserve bound by at most $|S|$, by retaining all available sites of $S$ and taking a reserve on the rest. Relabel terminals by whether $S$ certifies that output. This costs no states and requires no separate program per possible output. Apply the graph theorem to all program and certificate pairs.

The effective retest set on a physical history is the union of the sources of retested addresses and the sources probed through two different addresses. This uses the [exact projection law](../replication/README.md), including the treatment of fixed-query cycles. Only positive inputs need the cost bound.

### Ordinary formulas with a common pool

For the [prefix representation](../README.md), put $t=\lceil\log_2(100v)\rceil$ and take $n$ assignment bits with $(8d+3)t\le n\le t^2$. The physical length $B$ is at most $6000vt^6$. Fix any polynomial exponent $d$. For every sufficiently large even $v$, allow $2^H$ programs, each with its own $H$ free parity equations and its own index interpretation. Suppose that across the terminals there are at most $B^d$ different filters. No bound on repeated names is needed.

On every well-formed satisfiable formula at least one branch within its promise must reach a terminal retesting at most $\lfloor v/95\rfloor$ distinct physical positions. Each terminating branch within its promise must name a filter containing exactly one satisfying assignment. The theorem forces more than $2^{\lfloor v/D\rfloor}$ states in some program. Use the joint affine construction on the common pool. Membership of the designated assignment in the output column is a decision test on every admissible output, so $g=0$. The hard formulas all have a satisfying assignment. The budget is relative to the number of varying positions.

### Proof map and verification

* [FiberLiftWiring](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberLiftWiring.lean) proves `observation` and `light`. [FiberLiftPins](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberLiftPins.lean) proves `extra` for arbitrary supplementary observations supported on $S$, and `pin_iff`.
* [FiberLiftResult](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberLiftResult.lean) and [FiberLiftCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberLiftCover.lean) prove `transfer`. [FiberLiftSelector](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberLiftSelector.lean) specializes to exact isolation.
* [FiberLiftPool](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberLiftPool.lean) and [FiberLiftPolynomial](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberLiftPolynomial.lean) give `pool_lower` and `polynomial`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FiberLiftPolynomial
lake env python3 -B ../../tools/witness-rigidity/replay.py FiberLiftPolynomialAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/triggers/pull.py
~~~

[Declaration audit](../../../../FiberLiftPolynomialAudit.lean) · [Independent check](pull.py)

The control exhausts 50,688 signed projections with three inputs, three physical addresses and weights modulo 2, 3 or 4. In 25,920 cases the attainable range strictly shrinks. Ignoring the offset fails on 31,360. There are 405,504 tests of the supplementary reserve bound. On a three-site path, allowing an output on any subset of the eight words gives 640 independent input and permission-set pairs. The minimum certificate needs zero, one or two sites in 80, 528 and 32 of them respectively.

## Arbitrary terminal outputs on ordinary formulas

**Theorem** (`Trigger.unrestricted`). There are fixed positive integers $C,r$ with the following property for every sufficiently large even $v$. Use ordinary prefix formulas on $N=100vr$ assignment bits, with
$$
5+7v+7N \text{ symbol positions},\qquad
B=(5+7v+7N)(\lceil\log_2 N\rceil+2)
$$
physical bits. Any injection of the variable and operator names into the headers works. There exists a fixed valid list of at most $B^2$ affine filters. Now allow **all** subsets of the assignment space as possible terminal outputs.

Put $b=\lfloor v/C\rfloor$. Allow up to $2^b$ deterministic branching programs. Each program can have a separate promise given by $b$ arbitrary parity equations on the physical bits. The equations may be different in every program. In particular this covers a free preliminary tree of $b$ adaptive parity tests, by taking a program for each leaf. On every well-formed satisfiable formula require

* at least one program within its promise halts while retesting at most $\lfloor v/95\rfloor$ distinct physical positions, and
* every program halting within its promise returns a filter containing exactly one satisfying assignment.

Then **some program has more than $2^b$ states**. A retested position can be used arbitrarily many times. There is no condition on unsatisfiable formulas. The stronger formulation `Lower` admits general light additive observations and arbitrary indices interpreted separately in each branch. The output depends on the branch and terminal state. If it also gets free inspection of the full formula, this model no longer applies.

This is an exponential lower bound in the varying bits and in the number of symbols. In physical bits the lower bound is $2^{\Omega(B/\log B)}$ and the allowance is $\Theta(B/\log B)$ distinct retested positions. The constants are large. The proof gives no unrestricted circuit bound.

### Why a singleton output does not defeat the theorem

Take a graph from the [parity theorem](../corners/README.md#retesting-with-free-parity-observations). Use $100v$ labels, naming each edge once and leaving surplus labels unused. For a setting $(A,d)$, let $P_i(y)$ mean that $A\cap y$ meets a group naming an edge incident with $i$. Use
$$
[y=d]\ \vee\
\left[\left(\bigvee_i P_i(y)\right)\land
       \bigwedge_i\left(\neg P_i(y)\vee x_i\right)\right].
$$
Each varying input $x_i$ occurs just once, as a constant payload. These are all satisfiable. For an independent input the sole solution is $d$. A fixed setting alone would be easy since the singleton output $\{d\}$ works on every input.

The programs must work across settings. Suppose all programs had at most $2^b$ states. Even if the available lists are infinite, the sum of the numbers of states is at most $2^{2b}$. Apply [simultaneous choice](#simultaneous-choice) to their outputs with $L=100C$ and $r=2\lceil\log_2(4L)\rceil$. For $v\ge C$ we have $100v\le 2Lb$. Fix the resulting **one setting for all branches**. Each filter misses fewer than $4b$ labels. In particular no terminal can simply use $\{d\}$ for this setting.

Whenever a successful filter contains $d$, every edge with both endpoints selected has to be missed. Indeed, a singleton intersection at that edge would furnish a different satisfying assignment in the same filter. On an independent input choose a zero endpoint of each missed edge. Any other input on which that output succeeds and those sites remain zero must be independent. Hence at most $4b$ extra zero observations certify the output. The [certificate transfer](#certifying-a-terminal-by-extra-zero-observations) charges for all choices of these observations. With $H$ its observation limit, `ball_bound` and `reserve_bound` give
$$
2^b\sum_{j\le 4b}\binom vj\le 2^H,\qquad 4b+b\le H.
$$
This contradicts the graph bound. The order of choices is essential. The selected setting can depend on all programs and output labels, and the zero observations can depend on the input and output.

### Verification

* [TriggerPredicate](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPredicate.lean) gives `confined` and `local_certificates`. [TriggerTransfer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerTransfer.lean) and [TriggerUnbounded](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerUnbounded.lean) account for state-dependent outputs.
* [TriggerFormula](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerFormula.lean) realizes the tests in prefix syntax. [TriggerRates](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRates.lean) and [TriggerDimensions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerDimensions.lean) give the simultaneous budgets and valid menus.
* [TriggerPhysical](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPhysical.lean) proves `all_large`. [TriggerPrefix](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPrefix.lean) gives the direct output specialization and `unrestricted`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerPrefix
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerPrefixAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/triggers/terminal.py
~~~

[Declaration audit](../../../../TriggerPrefixAudit.lean) · [Independent check](terminal.py)

On a three-vertex path with two sites per edge, the independent stack evaluator checks 648 formulas across all 81 settings. It tests 5,308,416 pairs of a setting and an arbitrary terminal filter. Grouping by setting, successful inputs and missed labels, the minimum number of zero observations over independent input cases is zero in 180 cases, one in 964 and two in 106. The selected middle vertex against the singleton filter needs two.

## Exponentially many survivors

How much can we weaken isolation? A terminal can now leave **any nonempty set of up to $K$ solutions**. The formula is still promised satisfiable, and the same model of retests, parity observations and arbitrary output columns applies.

**Theorem** (`Trigger.exponential`). There are fixed positive integers $C,r$ such that for every sufficiently large even $v$ and every integer $t\ge0$, take
$$
N_0=100v(r+1),\qquad N=(t+1)N_0,\qquad K=2^{tN_0},\qquad b=\lfloor v/C\rfloor.
$$
Use the above layout with $N$ assignment bits, $5+7v+7N$ symbol positions and any injective header. With at most $2^b$ branches, $b$ free parity tests per branch and $\lfloor v/95\rfloor$ distinct retested physical bits, **some branch needs more than $2^b$ states**. Thus any fixed fractional saving $\delta>0$ in the exponent is enough. Choose $t$ with $1/(t+1)\le\delta$ to allow at least $2^{(1-\delta)N}$ survivors. For fixed $t$ the number of symbols is linear in $v$. The state exponent is measured in $v$, and its ratio to $N$ decreases with $t$. At $K=2^N$ the full column always works.

In fact split the coordinates in advance into a core of $100vr$ bits and a tail of $p=N-100vr$ bits. The conclusion holds even when the cap $K$ applies **separately for every core word**, so the total number of survivors can exceed $K$. Every split of these sizes works. The split may be chosen to suit the programs, provided it stays fixed across inputs.

### The covering argument

Let $P$ be any hereditary property of subsets of a finite observation space. Success means that the surviving set is nonempty and satisfies $P$. The blocks $W_y$ below are sets of observations indexed by core words. Write $q=2^{2b}$, the maximum total state count under the small-program assumption.

The exact criterion for escaping all small traces on $S$ is that $S$ cannot be covered by at most $q$ sets satisfying $P$. Equivalently, for every list of at most $q$ columns there exists $z\in S$ such that every column $F$ containing $z$ has $\neg P(S\cap F)$. Indeed, collect the traces satisfying $P$ and take an uncovered point. Conversely a cover gives a list with no such point. For a fixed observation map $\pi$, the test $|\pi(U)|\le k$ gives the exact threshold $|\pi(S)|>qk$, by partitioning image values. This criterion is sharp for the choice of a common point. It gives a sufficient condition for the program lower bound.

Use one block $W_y$ per core word, consisting of all its tail extensions. Freeze the terminal outputs first, and replace each $F$ by its set of heavy core words
$$
H_F=\{y:\neg P(W_y\cap F)\}.
$$
Choose one core setting against all these sets by the [simultaneous bound](#simultaneous-choice). Only now, with its core center $d$ known, use the covering criterion on $W_d$ to choose $z$. For every terminal with $z\in F$ we have $d\in H_F$.

Use $[w=z]$ as the equality disjunct and inspect only core bits in the other disjunct. Every independent input has exactly the solution $z$. Whenever an enabled label has a singleton hit $y\in H_F$, the solutions in $F$ include $W_y\cap F$. Heredity rules out success. Hence every conflict compatible with that successful terminal belongs to the fixed set of missed labels of $H_F$. The same extra zero observations apply. This proof uses neither disjointness of the abstract blocks nor a bound on the complexity of the filters.

For the local cap the covering hypothesis follows from $qK<2^p$. In the displayed dimensions $p=tN_0+100v$, so there is room even after charging for all branches and states. The tail is free only in the second disjunct. Leaving it free in the equality disjunct would destroy the single solution on independent inputs.

### What the observer can forget

* For a fixed projection $\pi$ counting at most $k$ distinct reports globally, it suffices that $|\pi(W_y)|>qk$ for every core word. This takes account of the tail information the observer actually retains. A projection onto the core alone fails this test.
* Within each block even a new report map picked **after seeing the survivors** can use $k$ reports with at most $D$ survivors per report exactly when the block has at most $kD$ survivors. Use `local_reports` and $qkD<2^p$. The proof pays for no enumeration of report maps.

[Dell et al.](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=9) discuss list isolation, where the output may be a list of transformed circuits. [Kawachi, Rossman and Watanabe](https://www.math.utoronto.ca/rossman/witness.pdf) study nonadaptive randomized queries to a hidden witness set. Here an output is a single fixed column selected by an input-reading program. Ambiguity is counted inside that column. The result concerns deterministic restricted input access.

### Proof map and controls

* [TriggerCapacity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerCapacity.lean) and [TriggerCovering](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerCovering.lean) prove `escape_iff`, `image_capacity_iff` and `count_capacity_iff`.
* [TriggerAmbiguity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerAmbiguity.lean), [TriggerRobust](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRobust.lean) and [TriggerThreshold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerThreshold.lean) prove the general transfer `robust`. The two conditions `fast` and `sound` are in `Bounded`.
* [TriggerBlocks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerBlocks.lean) and [TriggerPadding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerPadding.lean) realize the split in prefix syntax. [TriggerWidth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerWidth.lean) gives `broad`, the general hereditary version. [TriggerObservation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerObservation.lean) and [TriggerTolerance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerTolerance.lean) give `local_reports`, `Wide.observed`, `Wide.per_block` and `exponential`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerTolerance
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerToleranceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/triggers/capacity.py
~~~

[Declaration audit](../../../../TriggerToleranceAudit.lean) · [Independent check](capacity.py)

The control exhausts the 168 hereditary tests on four points, comparing 13,440 cover and escape cases. It checks 15,625 thresholds for fixed images and 400 for freely chosen reports. On a three-vertex path it tests 7,077,888 combinations of settings, tails, caps and filters. Among the selected conflict inputs there are 1,708,096 cases meeting the local cap while exceeding the global cap. Applying the confinement conclusion without requiring a heavy center fails in 4,644,424 cases.

## Every sufficiently large record length

There are absolute positive integers $D,r$ such that for every sufficiently large physical bit length $B$, set
$$
a=\left\lfloor\frac{B}{D(\lceil\log_2 B\rceil+2)}\right\rfloor.
$$
One even parameter $v=v(B)$ works for **every** naming, fixed signed layout and fixed filter list below. The logical input is the ordinary prefix formula of the [arbitrary-output theorem](#arbitrary-terminal-outputs-on-ordinary-formulas), with $100vr$ assignment bits. Its full binary encoding fits in $B$ positions. Each position of a physical record can hold a constant or one logical input bit with optional negation. There is an injective layout with no copies and a valid list of at most $B^2$ affine columns.

**Single program.** Any deterministic program that always selects an isolating index on these satisfiable inputs requires **more than $2^a$ states** if at most $a$ logical input positions have multiple physical copies and at most $a$ distinct physical positions are retested per input. The number of copies of each copied site and probes of each retested site are unrestricted within the record and machine. There is no bound on the size of the fixed filter list.

**Several programs.** Allow up to $2^a$ deterministic programs. Each can have its own layout, output table and entry condition of $a$ affine parity equations on its record. Assume the same copy bound on each layout.

* For each satisfiable well-formed formula, at least one eligible program must halt with at most $a$ distinct physical positions retested.
* Every eligible program that halts must return a filter isolating exactly one satisfying assignment of the **original formula**, including on runs over budget.

Some program still needs more than $2^a$ states. No efficient routing is assumed. The branch choice can convey up to $a$ bits. The layouts and tables can be large, but are fixed before the input arrives. Noisy or incomplete layouts need not be injective. If two formulas produce the same record for a branch, any eligible halting answer of that branch must work on both. This does not guarantee that any given fault leaves an answer accessible.

### How the transfer works

If a branch enters a cycle of fixed probes, treating that as a dummy output would create an extra halting branch with a correctness obligation. Instead make it query one designated logical bit forever in a self-loop. Chase fixed transitions everywhere else. This preserves states, halting, projected histories and the original terminal label. The eligibility tests pull back by adding copy coefficients and absorbing the fixed offset.

The exact cost in `Many` is the size of a union on the fast run. Take the images of retested nonconstant addresses and all logical sites reached through two different addresses. Unvisited copies cost nothing, and a site common to the two sets is charged once. A union of size at most $\lfloor v/95\rfloor$ suffices. The two separate allowances follow since $2a\le\lfloor v/95\rfloor$. More general additive observations are allowed under [the reserve bounds](../corners/README.md).

For the lengths, write $L(v)$ for the logical bit length with replication parameter $r$. Above the threshold for the earlier proof take an even $v$ with $L(v)\le B<L(v+2)$. The lower estimate $16(100vr+2)\le L(v)$ implies $100(v+2)r\le B$. Hence
$$
B<800r(v+2)(\lceil\log_2 B\rceil+2).
$$
For the earlier state divisor $C$, take $k=\max(\lceil C/2\rceil,95)$ and $D=1600rk$. Then $2ak<v+2$, so evenness gives $2ak\le v$. This buys both the state exponent and the retest bounds. The choice of logical dimensions depends on $B$. The conclusion does not quantify over every smaller prefix capacity.

### Verification

* [ProbeDivergence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProbeDivergence.lean) gives `faithful_iff`. [FiberLiftEncoded](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FiberLiftEncoded.lean) transports the coverage and soundness requirements separately.
* [TriggerRecords](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerRecords.lean) gives the single-program version. [TriggerLayouts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLayouts.lean) proves `Lower.many` and `Many.copies`. [TriggerLengths](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerLengths.lean) and [TriggerEnvelope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriggerEnvelope.lean) give `Trigger.every_length`.
* [Independent tests](records.py) compare 3,981,312 runs over signed three-site layouts of two logical bits. These include 423,936 runs entering a fixed cycle from the start and 73,728 halts where distinct physical addresses cause a logical retest. They also check the parity substitution and 36,722 length and divisor combinations.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerEnvelope
lake env python3 -B ../../tools/witness-rigidity/replay.py TriggerEnvelopeAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/triggers/records.py
~~~

[Declaration audit](../../../../TriggerEnvelopeAudit.lean)
