# Which shared states can succeed together?

At a cut of a computation, the left input $x$ and right input $y$ can join through any one of a finite set of states $I$. If three states each check one rectangle, the answer matrix has rank at most three when at most one state can succeed. Permitting any pair raises the sharp bound to six. Allowing all three together raises it to seven.

These counts concern **states**, even if many histories reach the same state. The proof allows unlimited local processing, reuse and correlation between the different tests on a given side. Its hypothesis is that the two sides join by the specified local tests.

## Exact bound

At state $i$, take a relation $R_i$ on finite nonempty alphabets $A_i,B_i$ and put $r_i=\operatorname{rank}_K [R_i]$ over any field $K$. Each side supplies a local letter and may disable the state. Let $S_i(x,y)$ mean both sides enable $i$ and the letters pass $R_i$. Let $F$ be any family of subsets of $I$ closed under taking subsets. Require the set of simultaneously successful states to belong to $F$ on every input pair. Then

$$
\operatorname{rank}_K[\exists i,\ S_i(x,y)]
\le \sum_{\varnothing\ne T\in F}\prod_{i\in T}r_i .
$$

Equality is attainable for every such $F$ and every list of local relations. Give each side an independent choice of a set in $F$ and a tuple of letters. Enable precisely the chosen states. The proof of equality also works for the empty family with empty input sets. With a fixed implementation only a subset of the combinations may be reachable.

* **Rectangles.** A state tests a left predicate and a right predicate. This is the one-letter case with rank one per local test. A cover with multiplicity at most $d$ by $m$ rectangles can explain rank at most $\sum_{j=1}^{\min(d,m)}\binom mj$. The attaining example is intersection of two sets of size at most $d$.
* **Budgets.** At $i$ the left letter is a price, the right letter a budget in the same finite partially ordered set. The test is $a\le b$. Its matrix has determinant one by triangularity in a linear extension. Thus $r_i$ is exactly the number of levels, even for incomparable levels. With $r$ levels at each state and at most $d$ successes the summands in the binomial formula acquire a factor $r^j$. Without a multiplicity restriction the answer is $\prod_i(1+r_i)-1$.
* **Shared information.** If the right side needs the left history as well as the state, that dependence needs its own rank bound. Calling everything one state and testing equality on the two full inputs would allow arbitrary identity matrices at that state.

[A shared budget](budgets/) changes the calculation. When every state offers a price in the same finite poset, each nonempty permitted set contributes just the number of prices. The exact menu size is additive across individually available states.

## Why the product contributions add

A more general observation is a multilinear polynomial

$$
f(v)=\sum_{T\in F} a_T\prod_{i\in T} v_i .
$$

Take arbitrary field-valued local matrices $M_i$. On input $(x,y)$ let $v_i$ be the selected entry when enabled on both sides and zero otherwise. The sharp rank bound is the sum of $\prod_{i\in T}\operatorname{rank} M_i$ over $T\in F$ with $a_T\ne 0$, including an empty product of one for a nonzero constant term. For this statement the allowed sets of enabled states on either side in the attaining example are exactly the members of $F$. No closure under subsets is needed for the polynomial identity itself.

For the upper bound, each monomial is a restriction of a tensor product to the letters actually supplied. Repeated inputs are harmless. Disabling amounts to zeroing rows or columns of the factors. To see equality, keep the full letter tuple with each chosen set. Set up a block diagonal matrix with blocks

$$
D_T(x,y)=a_T\prod_{i\in T} M_i(x_i,y_i).
$$

Each block has the claimed rank by multiplicativity, with unused coordinates just repeating rows or columns. To evaluate the polynomial, sum the blocks indexed by subsets of both chosen sets. This is left and right multiplication by subset incidence matrices, preserving the letter tuples. These matrices have determinant one, since a strict inclusion decreases cardinality in the direction of summation. The rank of the block diagonal matrix survives intact.

For Boolean inputs use $1-\prod_i(1-v_i)$. A monomial outside $F$ vanishes by the simultaneous success condition. Every nonempty remaining monomial has coefficient $1$ or $-1$, nonzero even in characteristic two.

## Sources and scope

The AND composition identity relating communication rank and monomial sparsity is classical, see [Buhrman and de Wolf](https://arxiv.org/abs/cs/9910010) and [Beniamini, §5.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol241-mfcs2022/LIPIcs.MFCS.2022.16/LIPIcs.MFCS.2022.16.pdf#page=11). [Lee and Zhang, Theorem 7](https://arxiv.org/abs/1003.1443) give a rank formula for strongly balanced sign gadgets. [Pitassi and Robere, §3](https://www.cs.utoronto.ca/~toni/Papers/pr-stoc18.pdf#page=8) treat rank lifting over arbitrary fields with good gadgets. A local test with an extra zero row and column has the separation needed for the full cube. The argument here keeps the particular hereditary family of simultaneous successes, allows different rectangular tests and proves attainment on just the permitted offers. Compare the [single trace case](../).

Rank constrains the number of rectangles in an unambiguous accepting partition. A lower bound on that number does not charge a shared gate once per accepting transcript. All bounds here refer to specified cuts and observations.

[More than two players](intersection/) can force a growing number of disjoint boxes even when the tensor rank stays fixed. Counting many two-player sections at once makes the extra cost visible.

## Verification

The [Lean modules](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `JointRank`.

| Modules | Results |
|---|---|
| Tensor, Words | Rectangular tensor rank and rank on full words |
| Incidence, Lift, Bound | Block diagonalization, `exact_rank`, `bound` |
| Union, States, Exact | Boolean restriction, `transfer`, `through`, `sharp` |
| Availability, Budgets, Counts | `shared`, `budget_sharp`, `limited_weight`, `cover_iff` |

[Independent elimination](simultaneous.py) checks 480 ordered and discrete budget tables on three states, 1,944 signed polynomial lifts with rectangular factors, and 768 examples with shared inputs. The fields are the rationals and prime fields of orders two, three and five, with the first three used for the last test. Keeping two binary chains always enabled gives rank two, compared with eight when omissions are allowed.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.JointRankCounts
lake env python3 -B ../../tools/witness-rigidity/replay.py JointRankAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/simultaneous.py
```
