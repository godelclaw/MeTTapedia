# When one dispensable bit costs as much as the verdict

Let a Boolean function $f$ on $n>0$ bits have a certificate reading at most $n-d$ bits on **every** input, with $d>0$. How rarely can $f$ differ from parity? What does it cost to name a position where changing the bit preserves $f$?

For uniform input, the fraction of parity errors is at least

$$
\frac{d}{n+d}.
$$

**Equality is attainable exactly when $n=(2^m-1)d$ for some integer $m$.** For every function attaining equality the following three tasks have precisely the same possible query trees up to relabeling their answers.

1. Give the value of $f$.
2. Name any one bit that can be reversed without changing that value.
3. Give any set of $d$ positions that can be varied jointly without changing that value. This names a shortest certificate by its complement.

The two search outputs omit both the value and the bits of the certificate. For $d<n$ each task must inspect all $n$ positions in the worst case and at least $n-2d^2/(n+d)$ on average. For every attainable pair $(n,d)$ there is an example attaining both costs simultaneously. In the case $d=n$ the function is constant and the optimal average is zero.

| Bits | Jointly dispensable | Bits in a shortest certificate | Minimum average in the examples |
|---:|---:|---:|---:|
| 3 | 1 | 2 | 2.5 |
| 7 | 1 | 6 | 6.75 |
| 9 | 3 | 6 | 7.5 |
| 14 | 2 | 12 | 13.5 |
| 15 | 1 | 14 | 14.875 |

## The local obstruction

For **any** Boolean function, the test for passing from a safe position to a verdict is a single forbidden square. If two parallel edges are constant in one direction, their values must be the same. A violating square admits one common safe answer on a line whose verdict varies. Conversely, on a cylinder with a shared safe position the square condition forces equality across every edge. The cylinder is connected. Apply the [leaf relabeling theorem](../certificates).

For example, the function returning the first bit of a two-bit word violates the test. Always naming the second bit costs zero reads while the verdict costs one.

## Why the count is so rigid

Write $E$ for the errors against one orientation of parity. Every edge preserving $f$ joins an error to a correct input. Every correct input has at least $d$ such edges, and each error has at most $n$. Double counting gives the bound even if only $d$ individual safe bits are promised. Equality forces exactly $d$ at each correct input and all $n$ at each error. In particular errors cannot be adjacent, ruling out the forbidden square.

Now use **joint** dispensability. At a correct input there is exactly one admissible mask of size $d$, the set of all safe positions. At an error, cross any edge to a correct neighbor. Its unique mask contains the crossed position and works back at the error. Two masks sharing that position would both work at the neighbor, forcing equality. The masks at every error therefore partition the $n$ coordinates.

Count a distinct admissible mask once, regardless of which histories find it. With these completion worlds the repository's [Bennett weakness](../../../../lean/mettapedia/Mettapedia/Algebra/QuantaleWeakness.lean) is one at a correct input and $t=n/d$ at an error. Then $(t+1)|E|=2^n$. In particular $t+1$ must be a power of two. The count was derived from the compatibility of masks under moves.

The partition also explains transfer in the other direction. Every constant cylinder with a free position contains a correct input. Its free positions lie in the unique mask there, which therefore works everywhere on the cylinder. On a singleton choose any available mask. Giving a mask always suffices to name one safe position.

## Attainment and the cost identity

Use the nonzero binary columns of length $m$, each repeated $d$ times. Color an input by the sum modulo two of the columns it selects. Reverse the parity verdict exactly at color zero. At a nonzero color the positions carrying that color are the $d$ safe positions. They can all vary jointly, since the color then stays within the pair consisting of the original color and zero. At color zero every column class works.

Let $Q(x)$ denote the set of unread positions of any correct procedure. Give savings $w(Q)$ for an omitted set, with $w(\varnothing)=0$. For every Boolean function,

$$
\sum_x w(Q(x)) = 2\sum_{x\in E} w(Q(x)).
$$

Indeed, on each nonempty fixed omitted set, flipping one of its members leaves the record and verdict unchanged and swaps the two parity classes. The identity also holds for replayable records outside decision trees and any commutative additive monoid of rewards. The equality case above ensures $|Q(x)|\le d$. With unit read prices this proves the average bound, with equality precisely when every error saves $d$ reads. The same identity with unit reward for any nonempty omission forces a full read somewhere when $|E|<2^{n-1}$.

In the construction, read the complement of any one column class. If the verdict is settled, stop. Otherwise read the rest. Every error stops early. This charges distinct input positions. The attaining tree also has depth at most $n$. Leaf relabeling charges no computation for evaluating a label.

## Context and checks

The edge counts at equality form an equitable two-partition of the cube. See [Bespalov et al.](https://arxiv.org/abs/1911.13151) and [Potapov](https://arxiv.org/abs/1101.3627). The construction uses the classical [Hamming columns](https://errorcorrectionzoo.org/c/hamming). The joint face condition gives extra structure, including the partition by shortest certificates. The results here concern the equality spectrum with that condition, exact answer transfer, and savings for arbitrary omitted sets. No novelty claim is made for perfect colorings or the code construction. These bounds concern queries to an unknown input of a known function. They do not prove a running-time lower bound for general algorithms.

The [audit](../../ParityFaceAudit.lean) lists the [Lean results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `ParityFace`. See `square_iff`, `density`, `equality`, `faced_iff`, `three_tasks`, `arithmetic`, `spectrum`, `savings`, `saved_eq`, `depth` and `attain`.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ParityFaceOptimal
lake env python3 -B ../../tools/witness-rigidity/replay.py ParityFaceAudit
python3 -B ../../tools/witness-rigidity/compatible/parity/checks.py
```

The independent tests compare the square and cylinder criteria over all 65,812 Boolean tables on one through four bits, check the equality implications, and enumerate all inputs of the five examples in the table.
