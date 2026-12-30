# Ground sets of intersecting set pairs

Write the smaller side of a pair first. Let $G$ be a family of distinct $t$-sets, with a set $C_A$ for each $A\in G$. Assume
$$
A\cap C_A=\varnothing,\qquad A\cap C_B\ne\varnothing \quad(A\ne B),\qquad t+|C_A|\le D.
$$
The ground set is $\bigcup_A(A\cup C_A)$. Indexing by $A$ loses nothing, since duplicate first entries would violate the intersection conditions.

The starting point is the [Bollobás inequality and its load bound](../persistent/README.md#a-bound-on-the-total-load-of-a-set-pair-system). The ground-set problem and the construction using all $t$-subsets of a common set appear in [Iarovikova, Kupavskii, Liu, Lobatskii and Shubin, Construction 2 and Theorem 2](https://arxiv.org/pdf/2611.36499#page=2). Their asymptotic result covers all ratios of the side sizes, including equal sizes. They also explain why the original proposed exact formula fails in the balanced case. We study the regime of fixed $t$.

## Controlling the first part of a random order

Let $S$ contain every member of $G$. Choose $T\subseteq S$ of size $t+1$, a disjoint set $X\subseteq S$ of size at most $D$, and any prescribed ordering of $T$. Insert
$$
M=2(1+2^{t+1})(2t+2)!\,D
$$
stop symbols into a uniform random ordering of $S$. Call the sites before the first stop early. With probability at least
$$
\frac{1}{2(t+1)!\binom{M+t+1}{t+1}},
$$
all of the following hold.

* All sites of $T$ are early in the prescribed order.
* No site in $X$ is early.
* Every entirely early member of $G$ is contained in $T$.

The proof is finite. At each step choose uniformly among the remaining sites and the stop symbols. If a stop wins, order the remaining sites uniformly after the threshold. In Lean this constructs an averaging operator with the required order probabilities. The chance a given $a$-set is early is $1/\binom{M+a}{a}$, and requiring a specific order divides it by $a!$. The formal lower bound also allows ties among the prescribed priorities.

For any $s$-set $Y$ with $s\le t$, at most $\binom{D-s}{t-s}$ members of $G$ contain $Y$. Delete $Y$ from each such member and apply Bollobás to the resulting pairs. For each possible intersection $Y=B\cap T$ with $B\not\subseteq T$, put $r=t-|Y|\ge1$. There are at most $D^r$ candidates of this type. Requiring $T\cup B$ to be early costs a factor at most $(2t+2)!/M^r$ relative to requiring $T$ early in a given order. Sum over the at most $2^{t+1}$ intersections and one further term for the forbidden sites in $X$. The choice of $M$ leaves at least half the ordered probability. If $D=0$, the family and $X$ are empty and the order condition alone suffices.

### Verification

* [PairGroundDraw](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundDraw.lean), [PairGroundEarly](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundEarly.lean), [PairGroundMark](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundMark.lean) and [PairGroundSample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundSample.lean) give `draw_uniform`, `draw_marked`, `draw_sorted`, `sample` and `weight_hi`.
* [PairGroundRows](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundRows.lean), [PairGroundRisk](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundRisk.lean), [PairGroundExclude](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundExclude.lean) and [PairGroundControl](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PairGroundControl.lean) give `Rows.codegree`, `slice_bound`, `clear_charge` and `controlled`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PairGroundControl
lake env python3 -B ../../tools/witness-rigidity/replay.py PairGroundControlAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/ground/sampling.py
~~~

[Declaration audit](../../../../PairGroundControlAudit.lean) · [Independent check](sampling.py)

The independent check uses rational probabilities of the stop position and enumerates all permutations on six sites for each of 510 ordered targets at $t=1,2,3$. It also verifies the formulas for the inclusion probabilities through 19 sites.
