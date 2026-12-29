# Information needed to choose a successful observation

Let $X$ be an input and $A$ a choice, with arbitrary finite joint law $J$. Each choice $a$ defines an event $E_a$ on the input. Its **prior** probability is measured against the same input marginal $\mu$ for every choice, even when $A$ depends on $X$. Set $p=\Pr[X\in E_A]$. If $\mu(E_a)\le e^{-R_a}$, then
$$
\sum_a \Pr[A=a,\ X\in E_a]\,R_a
\ \le\ I(A;X)+h(p).
$$

All logarithms are natural. Here $h$ is binary entropy, with $0\ln0=0$. In particular, if every event has probability at most $e^{-t}$ then $pt\le I(A;X)+h(p)$. In the case of certain success this gives $t\le I(A;X)\le\ln|\mathcal A|$. With an independent choice the direct bound $p\le e^{-t}$ follows by averaging.

The inequality uses standard relative entropy methods. Compare the [joint versus product event bounds](https://arxiv.org/abs/1903.03787) and [generalizations to other divergences](https://arxiv.org/abs/1912.01439). The useful feature here is that choices can have different prices. This retains the dependence on the observed choice when taking expectations.

## Proof

For each $a$ let $f_a$ have nonnegative values with $\sum_x\mu(x)f_a(x)\le1$. Assume $f_a(x)>0$ on the support of $J(a,x)$. Then
$$
\mathbb E_J\ln f_A(X)\le I(A;X).
$$
Indeed, for each positive joint mass $u$ let $v$ be the corresponding product of marginal masses. Apply $\ln z\le z-1$ to $z=v f_a(x)/u$ and multiply by $u$. The resulting inequality
$$
u\ln f_a(x)\le u\ln(u/v)+v f_a(x)-u
$$
continues to hold at zero mass with both weighted logarithms taken as zero. Summing proves the claim.

On $E_a$ take $f_a(x)=p\exp(R_a)$, and elsewhere take $f_a(x)=1-p$. These tests have mean at most one under $\mu$ and are positive on the required support, including when $p$ is zero or one. Expanding their expected log proves the bound.

For equality at certain success it suffices that each input law conditional on a positive-probability choice is $\mu$ conditioned on $E_a$, with $R_a=-\ln\mu(E_a)$ on those choices. The events may overlap. For example, choose a uniform cyclic interval of length $k$ on $n$ positions and sample a position uniformly from it. The marginal position is uniform, and the interval reveals exactly $\ln(n/k)$ nats.

## Verification

[AdviceChannel](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceChannel.lean) defines the joint law. [AdviceVariational](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceVariational.lean) proves the log inequality with zero atoms, [AdviceEvent](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceEvent.lean) constructs the tests, [AdviceInformation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceInformation.lean) proves the event bound, [AdviceAlphabet](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceAlphabet.lean) handles finite advice and independence, and [AdviceSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceSharp.lean) relates the entropy term to Mathlib and proves the equality case.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/information.py
~~~

The numerical control evaluates 46,592 combinations of joint laws and events, including 4,032 with certain success. On 23,490 combinations the inequality would fail without the entropy allowance. The control also checks 210 cyclic examples, including singleton and whole-space events.

## A distribution for all small sound programs

For some fixed integer $D>0$ and all sufficiently large even $n$ there is a simple bipartite graph $G$ on $n$ vertices of maximum degree 100 and a single distribution $\mu$ on its independent sets with this property. Every deterministic branching program with at most $2^{\lfloor n/D\rfloor}$ states that only accepts independent sets has
$$
\Pr_{x\sim\mu}[\text{accept }x\text{ while retesting at most }\lfloor n/95\rfloor
\text{ distinct variables}] \le \exp(-n/D).
$$
A retested variable may be queried arbitrarily often. Skipping and cycles are allowed. A program may abstain or loop, but every eventual acceptance must be sound, including over-budget runs.

The distribution gives an independent word with $a$ ones weight $179^{n-a}$ and conditions on having at least $43n+10a$ directed arcs between vertices whose own bit and all neighbors' bits are zero. The [live-arc estimate](../percent/README.md) ensures that conditioning costs at most a factor of 200. The [replication bound](../replication/README.md) controls the mass of **any** cheap accepting event inside this region. For $s$ states it gives the upper bound
$$
200s^{b+1}(n+1)^F\exp(1-n/M)
$$
with fixed positive constants $b,F,M$ from the block argument. [AdviceDecay](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceDecay.lean) takes $D=2M(200+b+1+2F)$ and $n\ge D^2$ to absorb these factors. [AdviceSource](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceSource.lean) proves the conditional estimate and [AdviceHosts](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceHosts.lean) proves existence for every sufficiently large half-size.

### Randomization, ambiguity and advice

Let each choice $a$ specify its own small sound program. Write $E_a$ for its cheap accepting event or any subset on the legal inputs.

* For any input-independent finite lottery on these programs, the average under $\mu$ and hence the minimum success probability on legal inputs are at most $\exp(-n/D)$. This allows each component to use a different order and merge states. Each deterministic component must be sound. A fresh random tape would need a simulation within the stated component size bound.
* If the choice can depend on the input, success probability $p$ under the same input marginal requires $I(A;X)\ge pn/D-h(p)$. Certain success costs at least $n/D$ nats. The soundness obligation for each program still holds off its chosen inputs.
* Even if any one successful choice suffices, the covered probability is at most $|\mathcal A|\exp(-n/D)$. Covering every independent set takes at least $\exp(n/D)$ choices, regardless of ambiguity.

[AdviceChoice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceChoice.lean) and [AdviceRandom](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AdviceRandom.lean) give these corollaries. Their hypotheses exclude a two-sided error guarantee alone. A component that accepts everything has cheap success on every legal word and violates soundness.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AdviceRandom
lake env python3 -B ../../tools/witness-rigidity/replay.py AdviceRandomAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/advice/programs.py
~~~

The control checks 33,824 program runs on up to three disjoint four-cycles. A program checks that one specified shore of each cycle is empty. Choosing a program uniformly and choosing uniformly among the successful programs give the same distribution of program names. Only the latter succeeds with certainty. The control checks the mass formulas exactly for three vertex weights and evaluates mutual information numerically on 1,752 positive joint atoms. These small graphs test the probability and soundness arguments only.
