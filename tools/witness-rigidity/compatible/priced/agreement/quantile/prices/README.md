# Which prices survive a change of correlations?

Give two requests fair bits. One possible pairing always disagrees. Sorting gives equal bits on every sample. The expected sum of the bits stays one. The price for disagreement falls from one to zero, and the price for agreement rises from zero to one. All three possibilities occur with the same marginals.

Fix finite ordered answer sets and legal tuples $R$ closed under coordinatewise minimum and maximum. The [ordered coupling](../) preserves the marginal at each request. What else can an observer infer from the marginals alone?

## Exact price tests

Define the exchange gap of a price $p$ on two legal tuples by
$$
D_p(x,y)=p(x)+p(y)-p(x\wedge y)-p(x\vee y).
$$

| Requirement for every legal law | Necessary and sufficient test |
|---|---|
| Sorting never raises expected price | $D_p\ge0$ on $R$, the submodular inequality |
| Sorting never lowers expected price | $D_p\le0$ on $R$, by negating the price |
| Sorting preserves expected price | $D_p=0$ on $R$, equivalently $p(z)=c+\sum_i q_i(z_i)$ on $R$ |

The additive representation need hold only on the legal domain. The [two-sample test](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SortedPriceExact.lean) proves necessity by giving unit weight to each of $x,y$. The [supporting price theorem](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SortedPriceModular.lean) also characterizes submodularity by additive lower bounds, one tight on each prescribed chain. It suffices to ask for tightness at each comparable pair separately.

[Budget gluing](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SortedPriceBudgets.lean) allows any family of observations on overlapping scopes. Each has its own legal sublattice, submodular price and upper bound. As long as they use common request orders and one-site marginals, feasibility of each observation separately is equivalent to feasibility of all together. The same scope may occur several times with different prices and legal domains. A bound on an expected price need not hold on every individual sample.

## A certificate independent of the price

Given a chain $T\subseteq R$, there is a list $L_z$ of pairs of incomparable legal tuples for each $z\in R$. All lists on $T$ are empty. For **every** price taking values in an abelian group, the function
$$
q(z)=p(z)-\sum_{(u,v)\in L_z}D_p(u,v)
$$
is additive across requests on $R$. See [Trace.certificate](../../../../../../../lean/mettapedia/Combinatorics/WitnessRigidity/SortedPriceCertificate.lean). The proof applies even when $R$ is a strict sublattice, and involves no division.

Extend the prescribed chain to a saturated one from the least legal tuple to the greatest. On a consecutive step $a<b$ choose a coordinate $i$ where $a_i<b_i$. For a legal tuple $z$, the join $a\vee(z\wedge b)$ is legal and lies between $a$ and $b$. It equals $b$ precisely when $z_i\ge b_i$. Consequently
$$
p(z\wedge b)-p(z\wedge a)
=\mathbf{1}_{z_i\ge b_i}(p(b)-p(a))+D_p(a,z\wedge b).
$$
Sum along the chain. Retain the pair $(a,z\wedge b)$ only if it is incomparable. The other gaps vanish, in particular all gaps for $z\in T$. The remaining threshold charges involve individual coordinates. [SortedPriceChain](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SortedPriceChain.lean) proves the induction over refinements. [SortedPriceExchange](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SortedPriceExchange.lean) proves the displayed identity.

For real probabilities or integer counts, let $w$ be any legal law and $v$ a legal law on $T$ with the same one-site masses and total. The [difference theorem](../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SortedPriceExpectation.lean) gives
$$
\sum_z (w_z-v_z)p(z)=\sum_z w_z \sum_{(u,u')\in L_z}D_p(u,u').
$$
The lists are selected before the price. This is a linear identity on the space of prices. It gives no running time bound for constructing a legal tuple from implicit constraints.

## Prior work and checks

This argument belongs to the theory of the Lovász extension, optimal transport and submodular functions on distributive lattices. Compare [Bach on products of chains](https://arxiv.org/abs/1511.00394) and [Fujishige on base polyhedra](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.26_04_309.pdf). The formal contribution here is the price-independent list identity, its exact converse tests and its use for many simultaneous budgets. These are restricted mathematical statements about observations and do not decide P versus NP.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SortedPriceExact
lake env python3 -B ../../tools/witness-rigidity/replay.py SortedPriceAudit
```

From this directory run `python3 -B check.py`. The control visits all 74 sublattices of the three-bit cube including the empty relation. For 14,290 prices with entries in $\{-1,0,1\}$ it compares the two-sample criterion with a direct test on laws of total three. Exactly 1,984 are preserved and 4,485 never increase, including the preserved ones. A separate computation checks 4,608 vector identities on formal price coefficients.
