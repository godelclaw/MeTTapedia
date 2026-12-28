# What must be cheap when negations are scarce?

Fix a family of input signals on a set $X$, with no independence assumption. A binary gate means AND or OR, a NOT is counted separately, constants are free, and a wire may be reused without limit. Write $L=2^{q+1}$. A single output $f$ has a **nested representation** if it is the low bit of a number $u(x)\in\{0,\ldots,L-1\}$ with monotone tests

$$
D_i(x)=[u(x)\ge i], \qquad 1\le i<L.
$$

Equivalently, the $D_i$ are decreasing by inclusion and $f$ is their parity. Equal or constant tests are allowed. The relevant price of a test is the number of binary gates in a circuit built from the given input signals with no NOTs.

**Size criterion.** At any allowance $q(n)=O(\log n)$, there are polynomial-size circuits using at most $q(n)$ NOTs if and only if there are such nested representations with a common polynomial price bound on every test. This is a nonuniform equivalence. Neither direction requires a uniform procedure to find the circuits or the ranks.

| Given | Guaranteed |
|---|---|
| A circuit with at most $s$ binary and $q$ NOT gates | Each test costs at most $s+q$ |
| Every test costs at most $b$ | At most $(L-1)b+2L-2q-4$ binary gates and $q$ NOTs |
| A shared monotone circuit computing all the tests in $a$ gates | At most $a+2L-2q-4$ binary gates and $q$ NOTs |

A large number of distinctions by itself cannot yield a size lower bound here. Conversely, to rule out a given budget $s,q$ it suffices to show that **every** bounded rank with the prescribed parity and respecting the input observations has some threshold costing more than $s+q$. A single expensive rank will not suffice.

## Derivation

Cut at the first negation in topological order, with input $p$ computed by a monotone prefix. Run the suffix with the NOT replaced by the two possible constants. Inductively obtain two ranks $u_0,u_1$ in $[0,M)$ where $L=2M$. For $p=0$ take $u_0$ from the branch with the NOT set to one. For $p=1$ take $M+u_1$ from the other branch. The offset is even. The middle test is $p$. Below the middle use $p\lor [u_0\ge i]$, above it use $p\land [u_1\ge i-M]$. A single test follows one branch, reusing the monotone prefix. Its overhead grows by at most one per negation. With no negations the only test is the output itself.

In reverse, negate $D_M$ once. For $1\le i<M$ form

$$
D'_i=(D_i\land\neg D_M)\lor D_{M+i}.
$$

These are the cuts of the rank reduced modulo $M$, so they preserve parity. Each round uses $2(M-1)$ binary gates. At length two only the final output bit remains. Summing the charges gives the decoder column in the table. The construction depends on nesting. For example, folding the string $0,1,0$ gives zero despite its odd parity.

The monotone parity decomposition goes back to alternation arguments, see [Blais, Canonne, Oliveira, Servedio and Tan, Theorem 1.1](https://arxiv.org/pdf/1410.8420#page=5). Branching on negations also appears in [Amireddy, Jayasurya and Sarma, Theorem 4.3](https://arxiv.org/pdf/2301.00136#page=17). The formulation here combines those ideas with explicit costs in both directions. The decoder uses a shared complemented threshold at each scale. The statement concerns unrestricted depth. There is no claim of an optimal decoder size.

## Consequences for CLIQUE

For $v$ vertices the input length is $N=\binom v2$ edge bits. Fischer's full inversion budget is $\lceil\log_2(N+1)\rceil$. Given a general circuit with $s$ binary gates, computing both polarities of every wire after inverting the inputs takes at most $2s$ further binary gates by De Morgan's laws. Thus at this budget a restricted lower bound $F$ implies a general lower bound $(F-I(N))/2$ with $I(N)$ the binary cost of the inverter. There are polynomial inverters, including the $O(N\log N)$ result of [Beals, Nishino and Tanaka](https://epubs.siam.org/doi/10.1137/S0097539794275136). The same simulation applies to $m$ relevant bits when $m<2^q$.

A smaller allowance does not give this implication by inversion alone. The simultaneous complements have $N$ strict drops along a maximal chain, requiring $N+1$ phases. And [Kardeş, Theorem 2.3](https://arxiv.org/pdf/2612.00464#page=5) gives a monotone family in P with a superpolynomial restricted lower bound at every fixed fraction below $\log_2 N$. Thus no transfer of superpolynomial hardness to general circuits for the same family can hold in that generality.

For HALF-CLIQUE specifically, [Kardeş, Theorem 4.2](https://arxiv.org/pdf/2612.00464#page=9) already implies the restricted lower bound for each fixed fraction below $1/2$ of $\log_2 N$. A theorem deriving a new unrestricted lower bound from this case would therefore give that unrestricted result outright. Strict containment of circuit classes alone does not settle whether a different implication exists. Polynomial padding to the inversion threshold changes the logical comparison. These applications use external results. The Lean proof here covers the size criterion.

## Checking the argument

In `NestedCost`, `split_gate` cuts the suffix with a separate Boolean input as in [essential input accounting](../restrict). `stack_tests` yields `encode`. The reverse direction runs through `fill`, `halve`, `consume` and `decode_shared` to `decode`. The family equivalence is [`polynomial_iff`](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/NestedCostFamily.lean). The finite lower bound criterion is `obstruction`.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.NestedCostFamily
lake env python3 -B ../../tools/witness-rigidity/replay.py NestedCostAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

Run `python3 -B check.py` in this directory. For every three-input truth table the script minimizes the maximum test price by dynamic programming. It independently counts drops, checks 14,700 small circuit states and evaluates the decoder on every rank through nine NOT gates.

| NOT allowance | Price 0 | Price 1 | Price 2 | Price 3 | Price 4 | Impossible |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 6 | 8 | 0 | 1 | 236 |
| 1 | 8 | 48 | 148 | 0 | 6 | 46 |
| 2 | 8 | 54 | 194 | 0 | 0 | 0 |
