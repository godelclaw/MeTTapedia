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
