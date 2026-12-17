# Why a shared correction needs tests beyond sparse masks

In the [shared correction question](https://opengoat.com/c/pnp/t/52a2921cb681061c7f6ecaef477d88204ff99354af1f8f5958e555ec0a3a9f30), one vector $E$ repairs every pair of single-site witnesses. The multiple of $E$ can depend on both letters. Can $m-k$ grow, where $m$ counts sites and $k$ counts auxiliary trits?

**A local obstruction fails even with a binary multiple of $E$.** For $m=6N$ sites, $5N+1$ trits suffice for a system of quadratic equations with the following properties.

* It rejects every forbidden input, for every witness.
* It accepts every legal input supported on at most two sites, with fixed singleton witnesses. Each double uses their sum or their sum plus $E$.
* It accepts every legal input with at most two nonzero marks, even when every site participates. A mark of one records $y_i=x_i\ne0$ in the coordinates below.
* All $x$ use baseline zero. Every permitted unit mask has one of two fixed increments, as in the [independent-choice question](../masks).

More strongly, for every $n\ge1$ **all masks of weight at most $n$** can be covered at once with both promises, with
$$
m=12672n,\qquad k=11616n+2,\qquad m-k=1056n-2.
$$
This is the Lean theorem `Hexagon.savings`. It also proves that the resulting system misses some legal input. Thus any proof of $m\le k+O(1)$ in the question must use more than soundness, the correction rule and this much completeness. **The bound for exact projection remains open.** With corrections depending only on the two sites, the [four-letter theorem](..) already gives $m\le k+1$ from soundness and the singleton and double tests alone.

## A quotient of six marks

A legal pair $(a,b)$ excludes $(1,2),(2,1)$ over $\mathbb F_3$. Equivalently $x=a+b$, $y=a$ satisfy $x=0\Rightarrow y=0$. The mark $x^2-(y-x)^2$ is binary precisely on legal pairs. The forbidden value is $-1$.

Write six marks as $m=(l,r)$, two triples. Let $a=(1,1,-1)$, $d=(a,-a)$. Store the first five coordinates of $m-m_6d$, denoted $\pi m$. This linear map loses exactly the direction $d$. In each block let $w$ be the five stored trits, let $v=(p,q)=(w,0)$ and let $P,Q$ be the sums of $p,q$. Use the **same bit** $h$ in every block. Test $h^2=h$ once. In each block impose $\pi m=w$ and require
$$
\begin{aligned}
L_i&=p_i^2-l_i+a_i(h-Q)p_i &&\text{independent of }i,\\
R_i&=q_i^2-r_i+a_i(h-P)q_i &&\text{independent of }i,\\
0&=L_1+R_1+PQ+h(P+Q).
\end{aligned}
$$
These are quadratics in the original inputs and the witness. The mark appears linearly. Using the mark in the products instead of a stored representative would raise the degree.

**Why the representative can change.** Add $td$ to $v$ and keep the requested marks fixed. The sums become $P+t,Q-t$. Each left expression increases by $t(h-Q)-t^2$, each right one by $-t(h-P)-t^2$. The remaining term in the last equation increases by $t(Q-P)-t^2$. The three increments sum to zero. Since $\pi m=w$, we can test the formulas at $v=m$ to classify their solutions.

| Shared bit | Accepted six-mark words | Count |
| --- | --- | ---: |
| 0 | All binary words with either triple blank, plus the all-ones word | 16 |
| 1 | The blank word and one mark in each triple | 10 |

This is a finite identity on $2\cdot3^6$ inputs, proved by kernel reduction in `Hexagon.shape`. If the bit test is dropped, $h=-1$ admits four nonbinary words, including $(0,2,0,2,2,2)$.

**Singletons and doubles.** A singleton stores the projection of its mark vector and sets $h=0$. Projections add. Set $h=1$ exactly when the two marks are both one, in the same block, on opposite sides. Then all other blocks are blank. Otherwise $h=0$ works everywhere. This is a single fixed coordinate direction in the whole witness. The coefficient really depends on the letters. For the same two sites on opposite sides, a one on both requires the second row of the table, and a one on just one requires the first. For the unit $y=e_i$ the mark is one at $x_i=1$ and zero at $x_i=-1$.

## Adding a linear range of masks

Use two sets of variables and one mode trit $t$. The first set is the preceding code, including $h$. The second is the [matching code](../masks) with $48n$ groups of 264 sites, 11 choices and $2n$ slots. Its $1056n$ trits give a binary vector $u$ by quadratic decoding. The existence theorem `Routing.tables` applies since $18\cdot24\le2^9$.

Require $t^2=t$. Multiply every first variable by $t$ and every second variable by $1-t$, requiring each product to vanish. Keep the matching code's selector and payload checks. Feed **marks minus $u$** to the first code. This substitution stays quadratic by linearity in the requested marks.

* At $t=0$ the backup is zero. This preserves all singleton and pair witnesses, with both extra parts zero.
* At $t=1$ the first code is zero. Its only accepted word at zero storage is zero, since no nonzero multiple of $d$ is binary. Therefore the marks must equal $u$. Matching covers every valid $y$ with at most $n$ nonzero coordinates.

There are $2112n$ six-site blocks. The Lean representation uses $43824n+3$ scalar equations, retaining redundant equalities to simplify indexing. For a dense failure, fix $x$ all ones and $y$ binary. In the first block set $y=(1,1,0,1,0,0)$. Both values of $h$ fail. The backup has only $3^{1056n}$ assignments, fewer than the $2^{12672n-6}$ ways to fill the rest. Every assignment determines at most one word.

## Discovery and finite controls

The six-site example was found by testing quadratic closure on marked singletons and corrected doubles. The search began with a linear dependence between singleton keys, followed by a choice of edges on which the switch turns on. The complete bipartite graph on two triples admits the concise formulas above. The quotient, equations and combination of both promises are the contributions here. The underlying [linear closure and matching methods](../masks) are independent of this example. We make no priority claim.

Run the two programs in this directory with Python 3.10 or later.

```sh
python3 -B local.py
python3 -B search.py
```

* `local.py` checks every mark word and switch value, every change of representative, all requested words against every stored key at binary switch values, and 3,234 double inputs on two blocks. Exactly 72 doubles use the correction.
* `search.py` classifies a limited model. A singleton mark has a fixed key, written linearly, with switch off. A double adds the two keys and sets one binary switch. Both blank keys with zero marks must work. Equations are arbitrary quadratics in keys and switch plus linear readings of the requested marks. Only soundness and those prescribed lifts are tested.

If the keys are linearly dependent, restrict to a minimal dependence of length $s$. Its kernel is one line with all entries nonzero. A linear change makes the first $s-1$ keys the standard basis. Relabel and negate the relation to make its first $p\le s/2$ signs positive and the rest negative. The last key then has the first $s-1$ signs as its coordinates. Restricting to this span and setting other marks to zero preserves soundness and the prescribed tests. Relabeling within sign classes, or interchanging equal-sized classes, preserves the line and acts by invertible linear changes on the quotient. We enumerate the orbits generated by these permutations on switch graphs.

The two blank words remove constants and pure switch terms on the binary domain. Row reduction on key features followed by marks gives the exact forced closure. A pure nonzero mark row forces a forbidden sign at zero key. Otherwise a row with no requested mark reduces either to a nonzero key remainder, in which case no mark is forced there, or to a pure mark remainder. Its negative is then the unique forced word. Equations annihilating the span realize this closure.

| Circuit size | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Sign and graph orbits | 1 | 4 | 10 | 50 | 272 | 2,600 |
| Successful orbits | 0 | 0 | 0 | 0 | 0 | 11 |

These counts are computational evidence for minimality in that model. They do not apply to a three-valued correction, to general input–witness interactions or to arbitrary functions of the letters.

## Lean proofs

The [sixteen modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) start with `Hexagon`. The [audit](../../HexagonAudit.lean) lists the declarations. From `lean/mettapedia` run `lake env python3 -B ../../tools/witness-rigidity/replay.py HexagonAudit`.

| Step | Declaration in `Hexagon` |
| --- | --- |
| Change of representative | `invariant`, `descend` |
| Exact list of admissible words | `shape` |
| Quadratic tests, including composition | `test_eq`, `eqs`, `check_quad` |
| Shared bit on a product of blocks | `one`, `two`, `check_sound` |
| Two modes and soundness | `combined_quad`, `combined_eq`, `all_sound` |
| Independent choices and a fixed correction | `increments`, `double`, `shared` |
| Missing inputs and rates | `gap`, `partial_of_routes`, `savings` |

**Design implication.** A compressed representation can lose one linear direction per block while a single shared bit repairs all double updates. Testing every double can still miss a failure that needs a third change. Check simultaneous changes that require incompatible values of the shared bit.
