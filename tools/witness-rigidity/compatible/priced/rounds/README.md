# How many observations does it take to use a representative family?

A finite menu $S$ of possible answers is known in advance. A request $x$ may accept many answers. At run time an **unknown set** $U$ of requests is active. Return an answer in $S$ that serves at least one member of $U$, or report absence exactly when none does. For priced witnesses a request specifies both a continuation and a budget. A compatible witness must also be affordable.

The cost counts deterministic yes/no questions in simultaneous batches. Each question must be monotone in $U$. In particular, one may name a pool $D\subseteq S$ and ask whether some member of $D$ serves any active request. Each subsequent batch and the stopping time may depend on the complete history. Local computation and reuse of earlier replies are free.

**Exact rule.** Let $t$ be the smallest number of answers covering every individually serviceable request. Let $\mathcal B$ be any set of allowed lists of batch sizes. A protocol exists if and only if

$$
\exists b\in\mathcal B,\qquad
t < C(b) = \prod_{i=1}^{|b|}(1+b_i).
$$

This holds even if the lower bound is tested only on finite active sets and the upper bound must handle arbitrary active sets. It suffices to fix one list of batch sizes and use only pool questions. The contents of the batches can still depend on earlier replies. The empty list has capacity one, as required for an entirely unserviceable menu.

For example, consider the three requests $1,2,3$ with answers covering $\{1,2\},\{1,3\},\{2,3\}$. Every two answers form a cover and no single answer does. Two simultaneous pool tests suffice and one arbitrary monotone question cannot work. Each pair of requests shares an answer. Pairwise separation alone misses the obstruction.

## The representative count is the right parameter

Write $E(x)$ for the acceptable members of $S$. To prove the lower bound, take a set $H$ of requests detecting every failing subpool. For every $D\subseteq S$ that fails to cover, include in $H$ one serviceable request missed by $D$. This needs at most $2^{|S|}$ requests, even for an infinite request space. Use only inputs of the form

$$
U(A)=\{x\in H:E(x)\subseteq A\}, \qquad A\subseteq S.
$$

Every monotone question about $U$ pulls back to a monotone question about $A$. Start from $A=S$. After fewer than $t$ deletions, some serviceable request survives because the deleted answers cannot cover $H$. Thus absence is incorrect. Any particular answer $w$ can be invalidated in at most one more deletion by removing $w$ from $A$. This argument works with overlapping sets $E(x)$.

For the upper bound, fix a minimum cover $D$. Regard the members of $D$ serving some active request as an unknown subset of a $t$-element set. Ordinary intersection questions about this subset are exactly pool tests. It suffices to find any member or certify emptiness. This reduction and the deletion argument are the two directions of `CoverChoice.selects_iff`. The protocol is allowed to be chosen separately for each known menu. The proof does not charge for obtaining a minimum cover.

For a continuation $x$ and threshold $a$ the acceptable answers are the compatible $w$ of price $p(w,x)\le a$. Covering every such request is exactly [priced representation](..). One direction uses threshold $p(w,x)$ and the other uses transitivity. For a finite universe $T$, let $h$ be the largest size of a submenu in which every member has a private continuation against equally priced or cheaper alternatives. Then

$$
(\forall S\subseteq T,\ \text{there is a protocol respecting }\mathcal B)
\ \Longleftrightarrow\
(\exists b\in\mathcal B,\ h<C(b)).
$$

Indeed $h$ is the largest minimum cover over the submenus. The schedule forced on a submenu attaining $h$ is good enough for every submenu. This is `CoverChoice.uniform_iff`. Prices can depend on the continuation and need only form a preorder.

## Why batch capacities multiply

A directed ball $B(x,n)$ consists of points reachable at cost at most $n$. Staying put is free and moves compose with additive cost. A question with an arbitrary reply is charged $m$ if the reply changes at most $m$ times along any directed path. Only comparisons between points reaching that history are required. Equivalently a potential in $\{0,\ldots,m\}$ strictly decreases on moves changing the reply. Take the longest remaining sequence of changes as the potential. For a batch of $m$ monotone bits under deletion, the number of positive replies works.

Set $k=\lfloor n/(m+1)\rfloor$. As long as a move of cost at most $k$ changes the reply, make such a move. After at most $m$ moves there is a center at which the whole radius-$k$ ball gives a single reply. This ball is inside the original one since $mk+k\le n$.

Apply this step recursively. **Some realized transcript** with charges $b$ is unchanged throughout a ball of radius $\lfloor n/C(b)\rfloor$, centered at total distance at most $n-\lfloor n/C(b)\rfloor$ from the start. This is `Protocol.stable_on`. No change of the final output is possible inside that ball. With $n=t$ the deletion argument forces the radius to vanish. The proof also covers replies that carry many bits but have few changes on reachable inputs.

For attainment let $c$ be the capacity of the remaining batches. With $m$ questions now, split up to $(m+1)c-1$ candidates into at most $m$ full groups of size $c$ and fewer than $c$ leftover candidates. Ask which full groups are hit. With no hit, continue on the leftover group. With any hit, choose one positive group and keep one member of it in reserve. Search the other $c-1$ candidates using the same remaining schedule. If all are absent, return the reserved member. At zero remaining rounds there are no unresolved candidates. Unused tests may be padded by empty tests.

## Sharp total budget

For at most $r>0$ rounds and at most $K$ questions on each realized path, write $K=qr+j$ with $0\le j<r$. The condition becomes

$$
t < (q+2)^j (q+1)^{r-j}.
$$

The balanced list uses $j$ batches of size $q+1$ and the rest of size $q$. If $t$ is exactly one less than the displayed product, every correct protocol must realize such a list up to permutation and padding by empty batches. To see the equality conditions, put $a=(q+2)/(q+1)$. The function $(m+1)/a^m$ on the nonnegative integers attains its maximum exactly at $q,q+1$. Multiply the inequalities and use $a>1$. Thus five questions in two rounds handle at most eleven independent candidates, and at that limit the split must be two and three.

## A colouring application

Consider the [Petersen spoke cut](../#petersen-verification) with the menu and the witness prices known. An active request specifies a colouring of the other side and an allowed price. The answer is a compatible affordable colouring in the menu for any one active request. The table gives worst costs over all menus and all assignments of the indicated number of ordered price levels. The Lean theorem `CoverChoice.petersen` includes improper assignments in the table of 243 colourings per side.

| Available levels | Largest minimum cover | One round | Two rounds | Three rounds | Fully adaptive |
|---:|---:|---:|---:|---:|---:|
| 1 | 12 | 12 | 6 | 5 | 4 |
| 2 | 18 | 18 | 7 | 6 | 5 |
| 3 or 4 | 20 | 20 | 8 | 6 | 5 |
| 5 or more | 21 | 21 | 8 | 6 | 5 |

For $d$ independent copies on the proper cycle colourings with $4d+1$ ordered levels, replace $t$ by $21^d$. This follows from the [support-rank and triangular certificates](../#the-sharp-support-rank-and-the-rate-of-independent-repetition) and `CoverChoice.repeated`. The price is assigned to the whole tuple. A single compatible tuple must serve a single active request tuple.

## What the interface costs

The one-bit pool test on the full menu already detects whether any answer exists. Extracting a witness can cost much more. Three independent candidates illustrate three boundaries.

* With the promise that at most one candidate is present, two simultaneous monotone questions suffice. Assign the three candidates distinct nonzero two-bit codes and ask whether each indicated group is hit. Without the promise the full set and certain pairs can give identical replies. Two monotone questions in one round cannot suffice.
* Without monotonicity one can encode a selected candidate, or absence, directly into two simultaneous bits. The cost of the selection is then hidden in the questions.
* With two rounds of one monotone question each, a witness can be extracted even without a promise.

A branch may also make additional observations that are already determined by its history. In `RoundCapacity.repeated_local` a protocol reads a bit and then its complement. The second answer costs zero **changes on that history**, although as a function on all inputs it has positive variation. This example separates a charge for variation from the count of physical reads.

The measured resource is access to the hidden set through the specified interface. An unrestricted circuit receiving an explicit input need not respect the interface. The theorem supplies no lower bound for such circuits and no separation of P from NP.

[Shared negations](negations) give an exact interpolation between monotone and unrestricted questions. With $m$ reply bits and $k$ shared NOT gates the batch contributes $\sum_{j=0}^m \min(2^k,\binom mj)$ choices. These factors multiply if only reported bits persist between rounds.

[Balanced maximal chains](balanced) control the multiplicity of each reply at every rank when a continuation can distinguish several visits to that reply.

[Persistent negations](persistent) have an exponential advantage over expiring ones for the same fixed visible schedule. The proof gives an exact criterion for selection from any partially ordered alphabet and a closed formula for bit histories.

### Relation to prior results

[Katona](https://www.renyi.hu/~ohkatona/paper_127.pdf) studied finding an excellent element with subset tests. [Gerbner and Vizer](https://arxiv.org/abs/1611.10133) give near-exact bounds for a fixed number of rounds in Theorem 1. Their Lemmas 4 and 5 already contain the nested floors giving the product obstruction for intersection tests. Retaining those floors through the last round and balancing the integral list yields the exact threshold in that model. The argument here also gives a transcript theorem for directed balls, arbitrary monotone questions, and a reduction from overlapping acceptable answers to minimum cover.

[Amireddy, Jayasurya and Sarma](https://arxiv.org/abs/2301.00136) characterize adaptive and nonadaptive monotone decision trees for a Boolean output via alternation along chains. Here many answers can be acceptable, and an algorithm must choose one. The argument spoils a chosen output by deleting it without having to prescribe a Boolean function first.

[Kawachi, Rossman and Watanabe](https://www.math.toronto.edu/rossman/witness.pdf) allow error in randomized nonadaptive witness finding on a hidden nonempty set. [Statistical two-round search](https://arxiv.org/abs/2605.15612) imposes an input distribution. The present conclusions concern deterministic worst-case success including the empty input.

## Verification

The two [Lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) audits name the individual statements.

| Modules in dependency order | Main conclusion |
|---|---|
| [RoundCapacity](../../../RoundCapacityAudit.lean) · Balls → Changes → Protocols | Bounded changes are equivalent to a bounded potential. An actual transcript preserves a directed ball. |
| Deletion → Batches → Blocks → Exact | Matching search strategies for any constraints on the lists of charges |
| Balance → Optimum, Batches → Pull, Controls | Integer optimum, rigidity at capacity, input maps and separating examples |
| [CoverChoice](../../../CoverChoiceAudit.lean) · Residual → Lower → Exact | Finite probes, adversarial path and matching subpool strategy |
| Prices → Petersen | Budget thresholds, private continuations, known-menu uniformity, one and several spoke cuts |

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CoverChoicePetersen
lake env python3 -B ../../tools/witness-rigidity/replay.py RoundCapacityAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py CoverChoiceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/rounds/check.py
```

The [independent checker](check.py) enumerates all $512$ incidence matrices on three witnesses and three requests. Their cover numbers $0,1,2,3$ have frequencies $1,301,204,6$. It tests all $512$ subfamilies of nine schedules, including the empty family and lists with zero-sized batches. It enumerates the attainable reply partitions directly and performs exact recursion inside each block. Sibling branches can use different permitted suffixes. A terminal block needs a common valid answer.

All $262{,}144$ comparisons agree between the predicted bound, all 20 monotone predicates on the restricted probe inputs, and pool questions on all inputs. A separate enumeration checks the maximum product and all equality cases on 77,506 lists with slack for one through six rounds and total budgets through twelve.
