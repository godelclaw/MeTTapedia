# Can one observer work at every scale?

A request $x$ admits answers $y$ for which $R(x,y)$ holds. Suppose a change from $x$ to $u$ gives a budget $d(x,u)$ for changing our answer. A **rule** $f$ answers every request acceptably and satisfies

$$
f(x)\ne f(u)\quad\Longrightarrow\quad e(f(x),f(u))\le d(x,u).
$$

It must choose the same answer whenever the same request recurs. The costs $d,e$ are symmetric and take values in one linear order. Diagonal values play no role. The request space $X$ may be infinite. The answer space $Y$ is finite and nonempty.

## A sharp alternative

A **counterrule** $g:Y\to X$ gives each answer a request that rejects it, with a strict bound on changing requests

$$
\neg R(g(y),y),\qquad
g(y)\ne g(v)\quad\Longrightarrow\quad d(g(y),g(v))< e(y,v).
$$

**For every acceptance relation exactly one side has a rule** if and only if both of these conditions hold.

* For each distinct $y,v$, the relation $x=u$ or $d(x,u)<e(y,v)$ is transitive.
* For each distinct $x,u$, the relation $y=v$ or $e(y,v)\le d(x,u)$ is transitive.

Ultrametrics satisfy both conditions. Only cuts made at levels from the other space matter, so the criterion also covers some non-ultrametrics. Ties belong to the answering side.

**Why exactly one?** Ignore the acceptance tests for a moment. Every pair of maps obeying the two price rules crosses at precisely one cell $(g(y),y)$ where $f(g(y))=y$. The composite strictly decreases the cost of each pair whose images differ. Minimize $e(y,f(g(y)))$ to obtain a fixed point after at most one more application. Two different fixed points would violate strict decrease. At the crossing, a positive and a negative certificate would contradict one another.

**Why at least one?** At the largest remaining off-diagonal answer cost $a$, partition requests by $d<a$, including equality of points. Between classes, every change of answer is affordable. Inside one class, answers must all lie in a single smaller answer class. Two different answers belong to the same smaller class if some distinct requests have cost at least their separation and strictly below $a$. These classes are transitive by the second condition. Thus the rule must work for **every** request class and can choose **some** answer class in each. Recurse on strictly smaller answer sets. Failure supplies one request class where every answer class fails. Glue the resulting counterrules within it. The two converse tests force endpoints of a nontransitive chain to take incompatible values.

A failure always has a witness on at most $|Y|$ requests, namely the image of the counterrule. Checking all such restrictions suffices even for infinite $X$.

## A four-request example

Use the same labels $00,01,10,11$ for rows and columns. Accept every off-diagonal cell. For distinct labels in the same first-bit group set $d=1,e=2$. Across groups set $d=2,e=3$.

* On any proper request subset, a constant missing label works.
* At level 1 alone, send each group to one label of the opposite group.
* At level 2 alone, keep all answers in group zero and flip the second bit.
* Across all levels together, the identity is a counterrule. No single rule works.

Here a level $a$ means checking only that pairs at input cost at most $a$ either keep their answer or pay at most $a$. The example works on the product of any two finite sets admitting fixed-point-free self maps. It attains the $|Y|$ bound.

## How many entries must be read?

Now $|X|=n$ and $|Y|=m$ are positive and finite. The cost tables are public. The $nm$ acceptance bits are independent unknowns. One query reads one bit. Local computation and the representation of the decision tree are free. All statements below assume the two transitivity conditions.

| Task | Exact deterministic worst-case number of acceptance probes |
| --- | ---: |
| Check a supplied price-legal rule | $n$ |
| Check a supplied price-legal counterrule | $m$ |
| Decide whether any rule exists | $nm$ |
| Return a rule, promised that one exists | $n(m-1)$ |

The first two counts follow directly from the independent bits on the corresponding graph. The last two have a common proof.

1. The recursive partition above gives an AND/OR formula for existence using every cell **exactly once**. Its top alternating sum is nonzero. Any correct decision tree must read every cell on some positive table. Otherwise pair each positive table with the table obtained by flipping the first missing bit on its transcript. The transcript stays fixed and the alternating weights cancel.
2. Run any promised selector, then verify its returned graph. This decides existence on all tables. On the full-reading positive input, the selector alone must have read every cell outside the graph it returns.
3. Conversely, fix **any** price-legal graph and read everything outside it. Among all feasible completions of the known bits there is a common valid answer. Otherwise their intersection has a counterrule. Every known cell of that counterrule must be zero. At its unique crossing with the omitted graph some feasible completion also has a zero, contradicting feasibility.

This proves a stronger scheduling law. A set of entries may be left unread by a fixed schedule **if and only if it lies in the graph of some price-legal rule**. Equivalently, it meets every price-legal counterrule in at most one cell. Two omissions in the same counterrule give two indistinguishable feasible tables. Start by rejecting exactly that counterrule and restore one of the two entries in turn. Each restoration admits a constant rule, and there is no common rule.

For any adaptive selector there is **an actual run on a feasible input** whose entire list of queries, in order and with repetitions, works as a fixed schedule for every feasible input. The output function can change. This preserves any restriction on the list alone. For nonnegative additive cell prices the optimum is the sum of all prices minus the largest weight of a price-legal graph. A price depending on the replies or on internal computation is outside this conclusion.

## The distinction calculus

For rational tolerances take $d(x,u)=a.\mathrm{distance}(x,u)+\delta$ and $e(y,v)=b.\mathrm{distance}(y,v)$, with $\delta\ge0$. The price condition becomes precisely `ExpandsAtMost`. The [earlier transfer theorem](../graded) identifies it with transfer of every visible finite-horizon task under a shift of the sensor threshold, provided at least two action words are available. Here the observer must also respect $R$. The same observer works for all those histories and thresholds. The query theorem counts probes to **find** such an observer at a specified allowance, assuming it exists.

With hierarchical distances and a finite set of distance differences, every row having an answer suffices for an attained minimum allowance $\delta_*$. When $\delta_*>0$ there is a single rejecting map with

$$
g(y)\ne g(v)\quad\Longrightarrow\quad
a.\mathrm{distance}(g(y),g(v))+\delta_*\le b.\mathrm{distance}(y,v).
$$

It excludes every strictly smaller allowance. A feasible map at $\delta_*$ certifies the upper bound. The lower certificate comes from the previous distinct threshold, so the weak inequality at the optimum is intentional. Every finite pair of hierarchies has such a finite scale set.

## Context and checks

[Lipschitz games](https://home.mathematik.uni-freiburg.de/mottoros/pdf/130912BadReducibilitiesOnTheBaireSpace.pdf#page=8) relate winning strategies on Baire space to nonexpansive maps and contractions. [Gurvich's read-once criterion](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KLNSW93/paper.pdf#page=1) characterizes monotone read-once functions by single intersections of minterms and maxterms. [Selection theorems](https://drkhamsi.com/publication/selection.pdf#page=9) also study nonexpansive choices under geometric hypotheses on the multifunction. The proofs here directly derive the paired cut criterion for arbitrary acceptance tables, the disjoint formula and the exact schedule criterion. They make no priority claim. An explicit table of independent bits gives no lower bound for a succinct input with internal structure.

The [independent enumeration](checks.py) checks all 373,248 combinations of three-by-three acceptance tables and symmetric cost pairs with off-diagonal costs in $\{0,1,2\}$. Of 729 cost pairs, 279 pass, including 135 outside the two-hierarchy subclass. The 26 distinct resulting rule families pass all 512 omission tests and an independent search over adaptive strategies. There are 49,392 checks of matching upper and lower allowances.

[Core audit](../../HierarchicalChoiceAudit.lean) · [Grade audit](Bridge.lean) · [Core sources](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) · [Grade sources](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus)

Main declarations include `complete_iff`, `crossing`, `small_test`, `once`, `omission_graph`, `forced`, `reuse`, `price`, `exact_price`, `whole_history`, `optimal_grade` and `graded_reads`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceScales Mettapedia.Cybernetics.DistinctionCalculus.GradedQueries
lake env python3 -B ../../tools/witness-rigidity/replay.py HierarchicalChoiceAudit
lake env lean ../../tools/witness-rigidity/compatible/hierarchical-choice/Bridge.lean
python3 -B ../../tools/witness-rigidity/compatible/hierarchical-choice/checks.py
```
