# What is the price of choosing a witness early?

A summary may preserve every budget test and still leave a decision for later. Consider an original row of cost zero on both inputs. One replacement costs $(0,1)$, the other $(1,0)$. Seeing the input first costs zero. Choosing one replacement now costs one in the worst case.

If the two inputs correspond instead to different availability sets, the price can be infinite. Suppose each replacement works on just one input. Each input has a free answer, yet no fixed replacement works on both.

[The Lean development](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/FixedWitnessModel.lean) treats the set of feasible entries and the cost of each entry separately. It characterizes this gap uniformly over arbitrary charges for the preceding history. In particular, it determines **exactly when the replacement decision can be moved before the next observation**.

## A finite test for all previous charges

Fix a row $w$ with at least one feasible continuation. Let $D$ be a finite set of alternative rows excluding $w$. Write $R(v,x)$ for availability and $p(v,x)$ for a real price. The arbitrary past charge $u(v)$ may depend on the row. Put $g_v(x)=p(v,x)-p(w,x)$.

* After observing $x$, a replacement is possible when some $v\in D$ works there with $g_v(x)+u(v)\le u(w)$.
* An early choice at slack $\epsilon$ is a single $v\in D$ that works at every input of $w$ with $g_v(x)+u(v)\le u(w)+\epsilon$.

We ask whether, for **every** $u$, the ability to replace after every observation implies the existence of an early choice. The early choice can depend on $u$.

For finite continuation sets, this implication holds precisely when one feasible $x$ for $w$ passes the following test for each $v\in D$.

1. If $v$ is missing at $x$, it passes automatically.
2. Otherwise $v$ must work at every feasible $z$ of $w$ and satisfy $g_v(z)\le g_v(x)+\epsilon$ there.

The forward use of a test is immediate. Choose a replacement that works at $x$. To see necessity, suppose no single input passes. For each rival take the maximum gap over the inputs where its test fails. Failure implies availability there. Set $u(w)=0$ and let $u(v)$ be the negative of that maximum. This rival is affordable at every input that fails its test. It cannot be an early choice, by failure at a maximizing input. Rivals with no failures can be priced out at one input. This gives a single set of charges for which every observation has a replacement and no fixed row suffices.

The implication can hold vacuously if one continuation has no alternative. The least **nonnegative** slack is then zero. When an adaptive cover exists and every rival has a hole on the original support, no finite slack suffices. Including $w$ among the replacements would trivialize nonnegative slack.

## Exact minimax value

For a nonempty finite set of inputs and nonempty $D$, with all entries feasible, put

$$
d(v,w)=\max_z g_v(z),\qquad
L(w,D)=\min_x\max_{v\in D}\bigl(d(v,w)-g_v(x)\bigr).
$$

The latter is the least slack. It has a second interpretation as the maximum saving from postponing the choice.

$$
L(w,D)=\max_u\left[
\min_{v\in D}\bigl(d(v,w)+u(v)\bigr)-
\max_x\min_{v\in D}\bigl(g_v(x)+u(v)\bigr)
\right].
$$

For the upper bound, choose an input attaining the minimum in $L$, then take a cheapest rival there. For equality take $u(v)=-d(v,w)$. The first term is zero and the second is $-L$. This formula compares real costs and allows arbitrary offsets. It makes no claim that an actual system reaches the maximizing offsets.

Equivalently, form the columns $(g_v(x))_{v\in D}$. Take their coordinatewise maximum. The price of choosing early is its distance in the supremum norm to the nearest **actual column**. Maximizing each coordinate separately and forgetting which column attained it discards exactly the information needed here.

## Composition with arbitrary continuation spaces

For any continuation space, use simultaneous strict inequalities. For every choice of thresholds $b_v$, suppose each $v$ can be excluded separately, at some feasible $z_v$ of $w$, by unavailability or $g_v(z_v)>b_v+\epsilon$. Require one feasible $x$ excluding all of them by unavailability or $g_v(x)>b_v$. This condition is equivalent to the original implication by taking $b_v=u(w)-u(v)$ and contraposing.

There is also an exact limit form. For every finite cap $B$ and every $\delta>\epsilon$, require one feasible $x$ where each available rival either has $g_v(x)>B$ or passes the finite test at slack $\delta$. Both qualifications matter. On an open interval a bounded gap may have no maximizer. An unbounded gap can exceed every finite threshold without having even an approximate maximizer. The examples include an instance where adaptive replacement really is possible.

**Product law.** Independently vary the two continuations, require both components feasible, and add their prices. In each component include the original alongside its alternatives, take the Cartesian product of these enlarged sets, then remove the pair of originals. This allows changing just one component. For every nonnegative $\epsilon$, uniform replacement at slack $\epsilon$ in the product holds exactly when it holds separately with nonnegative slacks summing to $\epsilon$. In particular the least nonnegative slacks add, allowing infinity. The past charges on pairs can be arbitrary, even correlated.

Here is why correlated charges do not increase the worst saving. Assign each pair its own strict threshold and a pair of inputs excluding it. Hold the second inputs fixed. For each first row apply the strict test to the strongest relevant threshold among its finitely many occurrences. This gives a common first input. Repeat for the second rows to obtain a common second input. Unavailable entries need no inequality. Conversely, two failures combine by adding their threshold assignments. The good slacks are upward closed and include their infimum when finite, because a finite list of strict exclusions has a common positive margin. Including the two originals as tests enforces nonnegative component slacks.

**Dependence matters.** Each of two binary choices can retain the original or change it. Changing the first costs the first bit and changing the second costs one minus the second bit. At least one choice must change. Independent inputs have a joint worst test $(1,0)$ and the slack is zero. Coupling the inputs to the same bit raises it to exactly one. Other restrictions can reduce the slack. The independent enumeration exhibits both a restricted set of reachable inputs and a restricted set of rival pairs with full projections that do this.

## Recovering the representative count

Suppose every row has one zero-slack test working against all rivals. In a finite live table this is equivalent to uniform zero-slack replacement on all offers. For fixed charges, say $v$ precedes $w$ when $v$ works wherever $w$ works and never costs more there. Assume distinct rows have different supports or have a nonconstant price difference on their common support when these supports agree.

* The order is antisymmetric under this separation assumption. Every [budget-preserving subfamily](..) of an offer contains all its minimal elements. Those elements already suffice. This proves uniqueness of the least subfamily for that offer.
* A subfamily is private exactly when it is an antichain. On a finite universe the worst minimum size over all suboffers equals the minimum number of chains partitioning the universe, by the [finite chain theorem](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureChains.lean).

A generic support table need not have this property. The two complementary replacements at the beginning show why checking only pairwise dominance can fail.

## Stability and its sharp constant

Suppose the support stays fixed. If every four-entry difference $g_v(z)-g_v(x)$ on available rectangles changes by at most $\eta$, any valid slack remains valid after adding $\eta$. This holds even with infinitely many inputs and unbounded prices. One proves it by translating each rival's threshold at a point witnessing strict exclusion. If that point is missing for the rival, use any common feasible input to translate its threshold. With no common input the rival never constrains a joint test.

Consequently row and column charges leave the uniform cost unchanged. Perturbing every price by at most $a$ changes the cost by at most $4a$ when finite. Equality already occurs for these tables with the original first.

$$
\begin{pmatrix}1&1\\1&1\\5&1\end{pmatrix}
\quad\longrightarrow\quad
\begin{pmatrix}2&0\\0&2\\6&0\end{pmatrix}.
$$

Every entry changes by one. The first table has a common worst test. In the second the two rival gaps are $(-2,2)$ and $(4,0)$, so either test misses a worst gap by four.

## Relation to previous work and scope

[Finite adaptability in robust optimization](https://arxiv.org/abs/2305.05399) asks how many recourse choices to commit in advance. Here the comparison is relative to a designated row and quantifies over all row charges. [Johnson and Kambites](https://arxiv.org/abs/1411.1630) study dominator matrices and closure under tropical convexity. For finite full tables the max-plus dominator of the hull of the negated price columns has entry $-d(v,w)$ in row $v$, column $w$, by their Lemma 2.4. Indeed the smallest normalized coordinate among max-plus combinations is attained on a generator, by choosing a term active in coordinate $w$. In particular $d$ has zero diagonal and obeys the triangle inequality. [Akian et al.](https://doi.org/10.1016/j.laa.2011.06.009) study best approximation in max-plus semimodules using Hilbert's projective metric. Here the admissible approximants are the individual normalized columns. The finite minimax identity is elementary. The development connects it to actual witness retention, inaccessible entries, arbitrary offsets, exact product composition and stability. No priority claim is needed for the separate ingredients.

These theorems charge for fixing one replacement before seeing an input. An unrestricted circuit can retain intermediate values and choose after more computation. There is no lower bound here on the cost of computing the adaptive choice, or on unrestricted circuits.

## Proof map and checks

All files in the table are under [WitnessRigidity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity), with prefix `FixedWitness`.

| Modules | Main statements |
|---|---|
| Model, Converse, Intersection | Finite test and arbitrary strict exclusions |
| Cost, Minimax, Product | Formula, attaining charges and independent full tables |
| Order, Width | Least subfamilies, private patterns and chains |
| Partial | Exact composition for actual test inputs with partial feasibility |
| Exchange, Closure, Independent, Additive | Repeated thresholds, closed set of slacks and unrestricted product law |
| Limit | Cap and approximation characterization |
| Reachability, Infinite | Coupling, missing support and nonattainment examples |
| Perturb, Sharp | Variation bound and extremal example |

[The audit](../../../FixedWitnessAudit.lean) checks 73 results. [An independent control](penalty.py) enumerates assignments of inputs to rivals and tightens the charge of each used rival until one assigned comparison binds. It agrees with the test characterization on all 18,954 three-by-three tables over zero, one and absence with a live original. The counts at costs $0,1,2,\infty$ are 14,874, 1,668, 396 and 2,016. It also checks 19,683 full tables, 5,184 independent products with partial supports, 46,656 unit perturbations and 43,740 combinations of separated complete tables and offset choices. These counts come from Python.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.FixedWitnessSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py FixedWitnessAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/selection/penalty.py
```
