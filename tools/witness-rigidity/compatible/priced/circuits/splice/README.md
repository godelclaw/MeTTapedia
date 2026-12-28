# How many pairs of histories can be exchanged?

At fixed control states of a deterministic computation, record two pieces of the transcript, $a$ and $b$. They may query different coordinates on every run. Put the input weight of each selected pair in a nonnegative matrix $P$. Write $\delta=\sum P_{ab}$. Take any relation $E$ containing the support. Two pairs $(a,b),(c,d)$ are partners when $(a,d),(c,b)$ both belong to $E$.

Suppose two probability vectors satisfy $P_{ab}\le C\mu_a\nu_b$ everywhere. Suppose also that the total weight of partners of any supported pair is at most $L$. Then

$$
\delta^3\le C^2 L .
$$

Here $L$ is an absolute weight. If every pair has partners of relative weight at most $r$ in the selected family, the bound is $\delta^2\le C^2r$. One may ignore zero-mass pairs entirely. The cost $C$ is an explicit assumption. For instance, under a product input law, independently run two deterministic query trees and select pairs of leaves with disjoint read sets. Their joint weights are bounded by the product of their individual leaf probabilities. The trees may both skip coordinates. Repeated readings across the trees can change the price.

## Proof and scope

Take the entrywise square root $M$ of $P$. Define $W$ as the total weight of ordered pairs of partners with product weights. Two Cauchy–Schwarz inequalities and one exchange give

$$
\left(\sum_{a,b}\sqrt{\mu_a P_{ab}\nu_b}\right)^4
\le \sum_{b,d}\left(\sum_a M_{ab}M_{ad}\right)^2
\le W\le\delta L.
$$

For the second inequality each term with four nonzero entries is at most the average of the two opposite products $P_{ab}P_{cd}$ and $P_{ad}P_{cb}$. Exchange $b,d$ in the second sum. The left side is at least $\delta^4/C^2$. The same argument bounds $(\sum q_{ab}P_{ab})^4$ by $W$ for **any** nonnegative prices satisfying $q_{ab}^2 P_{ab}\le \mu_a\nu_b$.

The unweighted argument is the usual four-cycle density inequality. The middle expression for a probability matrix is the trace moment used in [cycle mutual information](https://arxiv.org/abs/1805.03829). Here it bounds a relation on two actual input histories. The relation can depend on their observed transcripts, without a common partition of coordinates. This is relevant to [OpenGoat's question on skipping and rereading](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab). It makes no claim that the product price stays small in that model.

## Why the power three is sharp

Take the $q^2$ points and the $q^2$ nonvertical lines of an affine plane over a finite field. Put mass $q^{-4}$ on each incidence, with incidence itself as $E$. Uniform priors give $C=1$ and $\delta=1/q$. The partners of an incidence are precisely those on its line or at its point, since two distinct lines cannot meet in two distinct points. This gives
$L=(2q-1)/q^4=(2-1/q)\delta^3$.
Thus the exponent cannot be reduced with any absolute constant. Requiring all selected pairs in a single large rectangle would also fail on this example.

## Verification

The Lean modules run from `CrossMassGram` through `CrossMassSharp`. The main results are [the price comparison](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossMassAffinity.lean), [the cubic bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossMassBound.lean), [the history version](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossMassHistory.lean) and [the sharp family](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossMassSharp.lean). Run `python3 -B check.py` here for all 19,683 three-by-three matrices with amplitudes 0, 1 or 2, another 100 rectangular controls and direct partner counts over the eight prime fields through 19. The exchange step is strict in 10,776 of the small square cases.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CrossMassSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py CrossMassAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
