# Essential inputs pay for restriction

Consider a finite acyclic circuit with binary AND and OR gates, unary NOT gates, free constants and unrestricted fan-out. Count the two kinds of gates separately. Write $L_j$ for the least **binary** count under a budget of $j$ NOT gates.

Let $h$ be monotone on $m$ bits, all essential, with $m>0$. Starting with $T_0=h$ on fresh bits, form

$$
T_{j+1}=F(T_j(X),T_j(Y),h(Z)), \qquad N_j=(2^{j+1}-1)m .
$$

All three arguments use disjoint blocks. Use any monotone $F$ with $F(1,b,0)=b$ and $F(a,0,1)=a$. Majority works, as do $a\land(b\lor c)$ and $b\lor(a\land c)$. The following lower bound holds with sharing.

$$
\boxed{L_j(T_j)\ \ge\ L_0(h)+N_j-m.}
$$

The recursion and the first-negation argument are due to [Gülce Kardeş, Lemma 2.1 and Remark 2.2](https://arxiv.org/pdf/2612.00464#page=4). Her lemma gives the seed bound. The additional term here retains the entire increase in essential width, even in the case where the answer is extracted from an earlier wire. For one essential input and either asymmetric gate the bound is sharp for every depth. A binary tree with $N_j$ leaves uses exactly $N_j-1$ gates in that case.

## The local inequality

A signal is frozen if it varies initially and becomes constant on the restriction. Pullback along **any** input map is allowed. Project gates in order, eliminating binary gates with at least one constant input. Consider any demand $D$ for signals after a fragment. There are signals $U$ before it that determine every member of $D$, with

$$
\#\mathrm{frozen}(U) + \mathrm{projected\ binary\ cost}
\ \le\ \#\mathrm{frozen}(D) + \mathrm{original\ binary\ cost}.
$$

Work backwards. If a demanded gate is globally constant it needs no predecessors. A NOT operation passes a freeze through unchanged. A charged binary operation has no frozen input. An eliminated one can add at most one freeze, since if both inputs freeze then the varying output also freezes. Carry all other demands through by set union. This last operation handles reconvergence without counting a common wire twice. The intermediate counts cancel at composition.

For a nonconstant restricted output, the right-hand freeze count is zero. If any determining input set needs $d$ varying observations and at most $m'$ input signals still vary, at least $d-m'$ binary gates disappear. Count varying source wires before identifying repeated projected signals. For a constant output the extra unit matters. Freezing both inputs to a two-bit AND loses two inputs and saves just one gate.

## Ordered restrictions

A test is a restriction of a function $A$ to $B$ such that each pulled-back input is a constant or an input of $B$, and at most the essential width of $B$ many source signals vary. Suppose that below each accepting test point, in the order seen by the input wires, there is such a restriction to $C$. Above each rejecting point there is one to $D$.

Suppose $B$ needs excess $r$ without NOT, and $C,D$ need excess $r$ with at most $j$ NOTs. Excess means binary cost plus one minus essential width. Then $A$ needs excess $r$ with at most $j+1$ NOTs.

* With no NOT, restrict to $B$. Otherwise inspect the wire $g$ feeding the first NOT. It is monotone in the observation order.
* When $g$ agrees with the test answer, keep the prefix through $g$ on the restriction. The bound for the full circuit still applies since discarding the suffix can only lower projected cost.
* A disagreement at an accepting point makes $g$ zero throughout the lower restriction. At a rejecting point it makes $g$ one throughout the upper restriction. In either case remove that NOT, preserving the binary savings.

For the displayed recursion the test fixes $X=1,Y=0$. The left branch survives with $Y=0$ at any accepting $Z$, the right one with $X=1$ at any rejecting $Z$. Essential widths add by pulling back an arbitrary determining set to each of three disjoint slices. The branches can have different functions, widths and observation spaces.

## A quantitative instance

Use bipartite perfect matching on a $k\times k$ matrix. For each bit take a permutation matrix containing that edge and then delete it. This proves sensitivity at all $m=k^2$ inputs. With $n\ge16$, take $k=\lfloor n^{1/4}\rfloor$, $j=\lfloor(\log_2 n)/4\rfloor$. Then $N_j\le 2n^{3/4}\le n$. Ignore the unused bits. Fixing them back to zero cannot increase either cost. The function is explicit, monotone and in P by evaluating the matching tests and a linear-size tree.

By [Anup Rao, TR26-129, revision 5](https://eccc.weizmann.ac.il/report/2026/129/), the monotone matching bound is $2^{\Omega(\sqrt{k})}$ for sufficiently large $k$. Consequently every such circuit on $n$ bits with at most $j$ NOT gates needs at least

$$
2^{\Omega(n^{1/8})} + N_j-k^2
$$

binary gates. This specializes the argument of [Kardeş, Theorem 2.3](https://arxiv.org/pdf/2612.00464#page=5), which takes a different seed scale to maximize the negation allowance. The matching size estimate, polynomial-time membership and asymptotic arithmetic are external to Lean. The finite theorem takes the seed bound as a hypothesis. The example itself belongs to P, so this restricted lower bound carries no separation of P from NP.

## Proof map and verification

All theorem names below are in `GateBudget`. The [earlier OpenGoat source survey](https://opengoat.com/c/pnp/s/9c1c66b1d060d8dde454d1ff07d2e3222c9eaf9776e69fe22b73a8d07550051f) identified the original recursion. The formalization uses a local straight-line model. Available wires are identified by their Boolean functions but every instruction counts, including duplicates. A topological listing gives such a program from any DAG. In the other direction each use can choose any earlier wire with the indicated function, without a test for equivalence in the resulting circuit.

| Statement | Lean result |
|---|---|
| Local inequality and composition | `Tracks.gate`, `Tracks.chain`, `Builds.transfer` |
| Restriction, prefix and base costs | `Cost.restrict`, `Builds.earlier`, `Cost.tree` |
| General order criterion | `Window.step` |
| Disjoint slices and one step | `essential_pack`, `fork_hard` |
| Iteration and width | [`additive`, `copies_width`](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/GateBudgetIteration.lean) |
| Cube and matching | `Sensitive.essential`, `matching_sensitive`, `matching_bound` |
| Further monotone projections | `Projects.lower`, `Projects.amplified` |

From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.GateBudgetProjection
lake env python3 -B ../../tools/witness-rigidity/replay.py GateBudgetAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

From this directory run `python3 -B check.py`. The control enumerates three-bit programs with up to four binary instructions and one NOT, omitting duplicate signals and symmetric operand orders. Across 485,206 prefixes it checks 3,629,658 surviving nonconstant outputs and finds 2,040 failures when the output condition is dropped. It also checks the three ternary rules and recovers four as the smallest binary cost of three-bit majority in this budget.

## Disjunctions with no additive loss

Let $f$ be any Boolean function on $m$ essential bits, with $f(0)=0$ and $f$ nonconstant. Suppose a circuit with $q$ NOT gates and $s$ binary gates computes the OR of $2^q$ disjoint copies. There is a monotone circuit computing one copy with at most

$$
s-(2^q-1)m
$$

binary gates. For more copies, fix the surplus to zero and charge the savings by the restriction bound above. For $b\ge 2^q$ copies this gives $s-(b-1)m$. The bound is exact for every $m\ge1$ with $f$ the AND of its inputs, by the binary tree lower bound. If a seed has dummy bits, fix them to zero and use the number of essential bits for $m$.

[Darío Gabriel Cruz, TR26-361](https://eccc.weizmann.ac.il/report/2026/361/) obtains $s+\max(q-1,0)$. We use his first-negation dichotomy. The extra savings follow by treating the overridden bit as an independent input and tracking two outputs at once. The result also applies to heterogeneous branches with a common lower bound on excess.

### Why there is enough budget for the final OR

Split the copies into halves with outputs $B(x),C(y)$. Consider the input $g$ to the first NOT. There are two possibilities.

1. For some rejecting $x$, $g(x,0)=1$. Keeping that $x$ and varying $y$ freezes the NOT by monotonicity and leaves exactly $C$. Restriction pays for all fixed essential inputs.
2. On the section $y=0$ we have $g(x,0)\le B(x)$. If $g$ is constant there, restrict directly. If it equals $B$, keep just its prefix. Otherwise the restricted test $p$ is nonconstant and is a strict lower bound on $B$.

In the last case let $a$ be the original input. Replace the first NOT output with an independent bit $b$ and demand **both** $g(a)$ and the new final output $W(a,b)$. At $b=\neg g(a)$ the latter is the original answer. On the section force $b=1$ and write $H(x)=W((x,0),1)$. Then

$$
B=p\lor H .
$$

Indeed $p=1$ certifies acceptance and $p=0$ means that the forced value was correct. Also $H$ varies, since $p<B$ somewhere and $B$ has a rejection. Thus neither demanded output freezes.

Every determining input set for the pair must include all originally essential bits. To see this, compare two inputs agreeing on its original coordinates with the same arbitrary value of $b$. They agree on $g$, so they can be compared again at their common honest bit. If $H\ne B$, the independent bit must also be present since changing it alone changes $W$ somewhere. This bit freezes on the section and pays exactly for the corrective OR. If $H=B$ no correction is needed. The two-output inequality yields the full excess bound for the surviving half. Iterate until one copy remains.

This argument needs a hard restriction above each rejecting test point. It may depend on that point. The test itself must now tolerate one fewer NOT. The [formal statement](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisjunctionCostRise.lean) allows arbitrary observation spaces and arbitrary restrictions satisfying the price and order hypotheses.

### Sharpness of the copy requirement

For $f(a,b)=a\land\neg b$, the OR of $d$ copies has a circuit with at most $q$ NOTs exactly when $d<2^q$, with unrestricted binary cost. On an increasing chain flip the first and then the second bit of each pair. The output drops $d$ times. Conversely, use the number of second bits already set as the phase. On comparable inputs with equal phase all second bits agree, so the output is monotone. The [phase theorem](../choice) gives both implications. At $d=2^q-1$ the original seed still has no monotone circuit. This sharpness statement uses a nonmonotone seed.

### Additional checks

The proof chain is `detach` → `recover` and `needed_count` → `charge` → `restore` → `rise_at` → `pair_hard` → `extract`. The two-way interface is `phases_iff`. The sharp example is `pulse_iff`. All are in `DisjunctionCost`.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py DisjunctionCostAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

Run `python3 -B intervene.py` in this directory. The script tests every nonconstant monotone three-bit test and every four-bit response to the three inputs and the exposed bit. Of 123,392 cases with a strict certificate and varying output, 91,416 need a correction. For 846 cases the forced-bit experiment with both settings still misses an essential original input if the test is omitted from the demand. The script also checks the maximum number of drops up to nine pairs.
