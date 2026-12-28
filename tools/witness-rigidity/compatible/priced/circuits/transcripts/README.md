# What shared negations leave for other outputs

A circuit receives a finite set of Boolean signals on an arbitrary domain. Binary AND and OR gates cost one, NOT gates have their own budget, and constants and reuse are free. We ask for **one circuit** delivering every member of a set $F$ of $m$ outputs. On independent bits, each of $\neg x_1,\neg x_2$ needs only one NOT. The joint task needs two, because along $00,10,11$ some required output drops at each step.

## A common phase with priced cuts

Write $H=2^k$. For a phase $u(x)\in\{0,\ldots,H-1\}$, use the nested tests

$$
[2u(x)+f(x)\ge t],\qquad f\in F,\quad 1\le t<2H.
$$

Even cuts are shared by every output. Include them also for an empty demand. The individual price of a cut is the least number of binary gates in a monotone circuit computing it from the supplied inputs.

* A joint circuit with at most $k$ NOTs and $s$ binary gates gives a common phase with every price at most $s+k$.
* Given the phase and a common upper bound $b$ on those prices, a joint circuit uses $k$ NOTs and at most
  $$
  ((m+1)H-1)b + 2((m+1)(H-1)-k)
  $$
  binary gates. The first term can be replaced by the size of any shared monotone circuit computing all the cuts.
* For polynomially many outputs and logarithmically many NOTs, existence of a common phase with polynomial prices is equivalent to polynomial circuit size. The phase and circuits may be chosen separately at each length.

The forward proof splits the entire remaining circuit twice at the first negation, fixing it to each possible value. One rank for each branch suffices for all its outputs. A single cut follows just one branch, adding at most one binary gate for the split. The reverse proof reduces the ranks modulo half their range, using the [single-output fold](../layers) simultaneously. The complemented middle cut is the same for every output. At each round there are $mH/2$ new odd cuts and $H/2-1$ new even cuts, each formed with two binary gates. This gives the stated size after summing the geometric series.

## When a restriction buys back negations

Read the inputs of the NOT gates, in topological order, as a binary integer $u$ with the first bit most significant. Pad at the high end with zeros if fewer than $k$ gates are present. On comparable inputs, the first differing bit must increase, since it is computed monotonically given the preceding bits. If the entire transcript agrees, every output respects the comparison.

Consider a section $e$ of the input domain. Suppose the transcript prefixes after dropping $d$ low bits take at most two values on that section. The restricted computation uses at most $d+1$ negations, with **no increase in binary size**. If the prefix is constant it uses at most $d$. Indeed, the first nonconstant prefix bit supplies both polarities of the distinction between two cases. Every later prefix bit is a constant or one of these polarities. No computation of an external selector is needed.

This argument preserves the [binary savings on restriction](../restrict). If $j$ binary gates remain from $n$, then for each demanded subset $G$ there is an input subset $U$ determining $G$ on the original domain with

$$
j + |\mathrm{frozen}_e(U)| \le n + |\mathrm{frozen}_e(G)|.
$$

A frozen signal varies on the original domain and becomes constant on the section. In particular a nonconstant projected output with original essential width $w$ saves at least $w-v$ gates if at most $v$ input signals remain variable. Different demands can certify savings for the same restricted circuit.

### A sharp threshold for a reserve of outputs

Suppose that from each projected point there is an increasing sequence with $b$ steps on each of which some required output falls. The sequences may use different outputs and pass through different points. Every projected transcript is below $2^k-b$. Thus for $0\le d\le k$,

$$
b\ge 2^k-2^d
\quad\Longrightarrow\quad
\text{the projection uses at most } d \text{ NOTs at the original binary budget}.
$$

For $d<k$ one fewer mandatory drop can invalidate this conclusion. Take $2^d$ data bits and $2^k-2^d-1$ marker bits, require all complements and fix the markers to zero on the section. There are $2^k-1$ bits in total, so the joint task fits by Markov's theorem. The data alone have $2^d$ drops on a maximal chain, too many for $d$ NOTs at any size. Each marker flip is a mandatory drop above every projected point. The implication is formalized as `reserve`. The sharpness example here uses the classical inversion theorem.

## Combining obstructions of different sizes

Define
$$
J_0(a)=a+1,\qquad J_{d+1}(a)=(\lfloor a/2^d\rfloor+2)2^d.
$$
This operation records the next endpoint that exposes more than $d$ distinct nonconstant binary digits, counting a digit and its complement together. More precisely, for $0\le a\le b<2^k$ the interval $[a,b]$ has more than $d$ such columns exactly when $d<k$ and $J_d(a)\le b$.

To see this, record the positions of changes in each digit. These sets consist of the multiples of $2^i$ in $(a,b]$ and decrease by inclusion. Two binary columns agree up to complementation exactly when their change sets agree. At scale $d+1$, two consecutive multiples of $2^d$ give a strict inclusion and a nonempty next set. With at most one multiple, all subsequent nonempty sets coincide. The Lean proof counts distinct nonempty change sets.

Use the following charges on intervals in the input order.

| Evidence between $x$ and $y$ | Update from label $a$ at $x$ |
|---|---|
| Inputs increase | $a$ |
| A demanded output drops | $J_0(a)$ |
| A section lies between them and its cost rules out $d$ NOTs with the available binary gates | $J_d(a)$ |

The last row follows from the prefix restriction. For $d>0$, failure to reach $J_d(a)$ leaves at most two prefixes after discarding $d-1$ bits. For $d=0$ it leaves one transcript. The section can be a positive projection to a lower-bound instance, with the frozen-input savings above.

Start at zero anywhere and compose the charges along a path. **Reaching $2^k$ rules out the proposed circuit.** Even on infinite domains, if every path stays below that bound, taking the greatest reachable value at each point gives the least feasible labelling for these charges. This is exact for the label constraints. A feasible labelling alone does not construct cheap cuts.

Order matters. Starting at zero, scales $0,2,1,0$ produce $1,4,6,7$, while $1,2,0,0$ produce $2,6,7,8$. Only the second sequence rules out three NOTs by this test. These are arithmetic controls, with no assertion that a particular Boolean function realizes both sequences.

## Scope and verification

[Markov's inversion theorem](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Inversion/Markov.html) characterizes the budget without a bound on binary size. See also [Beals, Nishino and Tanaka](https://epubs.siam.org/doi/10.1137/S0097539794275136) on inverter size and [Amireddy, Jayasurya and Sarma](https://arxiv.org/pdf/2301.00136#page=17) on branching at negations. Here the shared phase is priced, and actual bit reuse yields interval charges with a binary savings certificate. These arguments apply to arbitrary fan-out but retain a bound on the number of negations. They give no unrestricted P versus NP separation.

In [the Lean sources](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CommonPhaseMarkers.lean) the namespace is `CommonPhase`. The main dependencies are

* `to_chart` and `of_chart` via `cuts_count` and `unwind`, then `polynomial_iff`.
* `binary_alternative` and `reuse`, then `transcript`, `joint_trace`, `fits`, `squeeze` and `reserve`.
* `labels_iff` and `labels` give `path_limit`. Use `cost_interval` for a projected lower bound. The digit calculation is `turn_iff` and `count_iff`.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseMarkers
lake env python3 -B ../../tools/witness-rigidity/replay.py CommonPhaseAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

Run `python3 -B check.py` here. The script compares a direct calculation of drops with every monotone phase on three inputs for all 65,536 ordered pairs of outputs. The columns count pairs by minimum worst individual test price. The diagonal agrees with the separate single-output calculation.

| NOT allowance | Phases tried | Price 0 | Price 1 | Price 2 | Price 4 | Impossible |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 25 | 96 | 240 | 39 | 65,136 |
| 1 | 20 | 46 | 1,212 | 13,870 | 2,572 | 47,836 |
| 2 | 887 | 46 | 1,908 | 62,946 | 636 | 0 |

Additional checks evaluate the shared decoder, compare actual digit columns on 175,274 intervals through nine bits and test the marker boundary on products of a cube with a chain.
