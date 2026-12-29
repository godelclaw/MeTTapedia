# The exact price of choosing a labeling before the column

Choose a law on maps $g:Y\to L$, where $M=|Y|$ and $q=|L|>0$. An adversary sees the law and chooses one column $S\subseteq Y$. After drawing the map, charge one unit for each $d\in S$ whose deletion leaves a missing label. Write that charge as $B(g,S)$.

The value is explicit for **any nonempty set of allowed column sizes** $J\subseteq\{0,\ldots,M\}$. Take class sizes $a_i$ summing to $M$ that differ by at most one. Set $v_0=0$ and for $1\le k\le M$ use

$$
p_r=1-\frac{[x^r]\prod_{i=1}^{q}((1+x)^{a_i}-1)}{\binom Mr},
\qquad v_k=k p_{k-1}.
$$

Then

$$
\min_{\mu}\ \max_{|S|\in J}\ \mathbb E_{g\sim\mu} B(g,S)
=\max_{k\in J} v_k .
$$

One law achieves every size simultaneously. Shuffle the points of any balanced partition uniformly at random. A dual strategy is to play a uniformly random column of any worst size. For example $M=10,q=5$ gives a worst size of six and value $110/21$. On five remaining points there are $2^5$ covering subsets among $\binom{10}{5}$.

This measures a constraint on the [expected deletion bounds](../coverage/README.md) used for arbitrary filter lists. A map chosen after the list is known has a different information constraint. In particular a fixed column of size $2q$ admits a map with zero charge, by giving every label two points.

## Why balancing works

Move one point $u$ from a larger class $A$ to a smaller class $B$. Every sample that loses coverage contained $u$, no other member of $A$, and at least one member of $B$. Fix $u$ and the other classes, send $B$ injectively into $A\setminus\{u\}$ and extend to a permutation. It sends each lost sample to a gained one. Under the new labeling, the labels on the image are the old labels with the two names interchanged. Under the old labeling the image misses $B$.

Target a specific balanced vector. Moving a point from an overfull class to an underfull one is always possible until the target is met. This increases the coverage count weakly at every sample size. Equal class sizes up to relabeling give equal coverage counts by permutation. The minimum need not be unique. For $M=4,q=2$ shuffling either $(1,3)$ or $(2,2)$ has worst loss two, although the losses differ on size three.

For any fixed labeling, a uniform $k$-set followed by a uniform deletion leaves a uniform $(k-1)$-set. Thus the average loss is at least $v_k$. Average this inequality over any competing law. Some fixed column of that size gives at least that much loss. Conversely a shuffled balanced labeling has the same loss on every column of a given size. The coefficient above is the count of covering subsets, obtained by choosing a nonempty subset of each class.

[Anceaume, Busnel, Schulte-Geers and Sericola](https://arxiv.org/abs/1504.03878) study optimal coupon distributions for repeated independent draws. Here a column consists of distinct points sampled without replacement. The minimax calculation also includes the deletion and the choice of column size. No efficiency assumption is made on how the law is represented.

## Verification

[LabelMove](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelMove.lean), [LabelExchange](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelExchange.lean) and [LabelOnto](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelOnto.lean) give the permutation injection. [LabelBalanced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelBalanced.lean) and [LabelQuota](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelQuota.lean) prove existence and simultaneous optimality. [LabelSymmetrize](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelSymmetrize.lean) proves the exact finite count in permutation form. [LabelMinimax](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelMinimax.lean) gives the saddle for arbitrary laws on finite seeds with real weights and every permutation-invariant column collection. The coefficient notation is the elementary counting interpretation of the permutation count.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelMinimax
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelMinimaxAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/minimax/balance.py
~~~

The control evaluates 1,055,538 individual deletions on all 6,688 maps with $0\le M\le6$ and $1\le q\le4$. It compares against polynomial multiplication, checks the shuffled law on every column, tests a biased mixture against the dual and separately checks all 1,024 columns for a balanced map in the fractional example.

## The logarithm is necessary for a common law

Suppose $q\ge2$ divides $M>0$. For **any** law on labelings, some single fixed column has expected loss strictly greater than

$$
\frac18\min(M,q\ln q).
$$

For Boolean cubes with $q=2^t$, this matches the order of the [two-stage affine construction](../coverage/README.md) together with the trivial upper bound $M$. The theorem concerns a common distribution chosen before the column. It allows arbitrary dependence among the labels of different points.

### A finite certificate

For class sizes $a_i$, inclusion-exclusion gives the exact numerator of the coverage probability

$$
\binom Mr (1-p_r)=\sum_{U\subseteq L}(-1)^{|U|}\binom{M-\sum_{i\in U}a_i}r .
$$

Write $Z$ for the number of unrepresented labels and $\mu$ for its mean. A fixed class of size $a$ is avoided with probability $\binom{M-a}r/\binom Mr$. For disjoint classes $A,B$, avoidance is negatively correlated. Given that both have been avoided so far, the probability of avoiding their union on the next draw is at most the product of the individual conditional avoidance factors, each conditioned only on avoiding its own class so far. Multiplying the factors proves the claim, including the case where a numerator vanishes.

Thus $\mathbb E Z^2\le\mu^2+\mu$. Cauchy–Schwarz against the indicator of $Z>0$ and the union bound give

$$
\frac{\mu}{1+\mu}\le p_r\le\min(1,\mu).
$$

Two explicit estimates hold even for unequal class sizes. If $a_i(1+c)\le c(M-r)$ for every $i$, with $c\ge0$, then $\mu\ge q\exp(-rc)$. Each avoidance factor is at least $1/(1+c)$. If $a_i\ge cM$ for every $i$, then $\mu\le q\exp(-rc)$. These suffice without limit theorems.

For the balanced partition each $a_i=M/q$. Choose $r=\lfloor\min(M,q\ln q)/4\rfloor$ and $c=4/q$. The lower estimate gives $\mu\ge1$, so $v_{r+1}\ge (r+1)/2$. The saddle point transfers this to one fixed column for any competing law.

### Replay

[LabelAvoid](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAvoid.lean) counts all one-point extensions. [LabelAvoidPair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAvoidPair.lean) gives the hypergeometric probability and negative correlation. [LabelInclusion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelInclusion.lean) gives the exact integer formula. [LabelUnion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelUnion.lean) is a reusable second moment argument for pairwise negatively correlated events. [LabelCoupon](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelCoupon.lean), [LabelAvoidExp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelAvoidExp.lean) and [LabelEnvelope](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelEnvelope.lean) give the finite inequalities above. [LabelScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelScale.lean) and [LabelWorst](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LabelWorst.lean) choose the size and prove the adversarial guarantee for arbitrary finite seeds with real weights.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LabelWorst
lake env python3 -B ../../tools/witness-rigidity/replay.py LabelWorstAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/minimax/coupon.py
~~~

The independent control compares inclusion-exclusion against polynomial multiplication and checks the pair and moment inequalities on 5,696 class vectors and 96,765 sample sizes, including empty classes. A further 1,785 balanced cases check the mean at the indicated scale.
