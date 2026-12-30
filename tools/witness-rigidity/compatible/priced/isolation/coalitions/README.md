# How many observations survive a coalition?

There are $D$ observations. Each label masks a specified subset. Write $L(t)$ for the fewest observations left visible after choosing at most $t$ labels and $\tau$ for the least number that mask everything. Assume a finite cover exists. Labels can overlap arbitrarily, and different observations may carry the same labels.

Equivalently, $D-L(t)$ is the [maximum coverage objective](https://thibaut.horel.org/submodularity/papers/feige1998.pdf#page=1) for a fixed label budget. The question here is extremal. What does knowing the full cover number force at **every** smaller budget?

## A sharp bound and two tests for equality

Write $D=q\tau+r$ with $0\le r<\tau$ and $D>0$. Put $x_+=\max(x,0)$. Then

$$
(\tau-t)_+\ \le\ L(t)\ \le\ q(\tau-t)_++(r-t)_+.
$$

One family attains the upper bound simultaneously for all $t$. Partition the observations among $\tau$ labels, with $r$ blocks of size $q+1$ and the others of size $q$. More generally, the following are equivalent.

* Equality in the upper bound holds at every budget.
* Equality holds at $1$ and $r+1$.
* Every label masks at most $q+1$ observations, and no $r+1$ labels have pairwise disjoint supports all of size $q+1$.

For example, block sizes $(3,3,1)$ pass the first test alone. Block sizes $(4,2,2,2)$ pass the second alone. The tests can coincide or become redundant for particular parameters. They concern exact values of the coverage objective. Computing these values may be costly.

### Proof

The lower bound follows by supplementing any choice with one label per exposed observation. For the upper bound, assign each observation to a label in a minimum cover and order the labels by decreasing assigned count. For $1\le t\le\tau$, either the first $t$ labels each have at least $q+1$ assignments or the remaining $\tau-t$ labels each have at most $q$. This gives the two pieces. The Lean proof uses successive deletions and proves the more general bound

$$
L(t)\le\max\big(q(|T|-t)_+,\ (D-(q+1)t)_+\big)
$$

for every cover $T$ and every nonnegative integer $q$. In particular, taking $q=1$ gives $L(t)=(\tau-t)_+$ as soon as $t\ge D-\tau$.

For equality, budget one limits every support. Budget $r+1$ excludes a packing of $r+1$ disjoint full supports because it would mask one more observation than allowed. Conversely, enumerate any $t$ labels. Those adding $q+1$ previously unseen observations have disjoint full supports. There can be at most $r$ such increments. This bounds the union by $qt+\min(t,r)$, proving equality up to $\tau$. The remaining budgets leave zero.

### Verification

* [ArrayCoalitionCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionCover.lean) proves the supplementation bound and existence of minimizers.
* [ArrayCoalitionGain](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionGain.lean) and [ArrayCoalitionTradeoff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionTradeoff.lean) prove the integral upper bound and the final linear segment.
* [ArrayCoalitionBalanced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionBalanced.lean) proves sharpness. [ArrayCoalitionPacking](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionPacking.lean) bounds unions via disjoint supports. [ArrayCoalitionEquality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayCoalitionEquality.lean) gives `two_tests` and `sparse_of_two`.
* [Independent enumeration](envelope.py) computes actual unions on all covering families of distinct nonempty supports on up to four observations and those with at most five labels on five observations. Of 215,189 covering families, 86,534 attain the upper bound at every budget.

From `lean/mettapedia` run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionEquality
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayCoalitionEqualityAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/coalitions/envelope.py
~~~
