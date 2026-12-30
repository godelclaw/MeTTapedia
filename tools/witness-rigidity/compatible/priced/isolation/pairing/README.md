# Pairing coordinates to cover every word

A local cost table $c$ is normalized by $c(x,x)=0$. Two words may share a filter when each feasible directed change between them has **strictly positive total cost**. Write $\chi_n$ for the least number of filters needed at length $n$ and $\rho$ for the limit of their $n$th roots. The [price and cycle results](../orders/README.md) give precise definitions, the proof that this limit exists, and the connection with information extraction in [Vora and Kulkarni](https://arxiv.org/pdf/2006.10641#page=11).

## A cover from a local check on two letters

Let the alphabet be $H\times P$, with $h>0$ groups and $m$ points per group. A pair consists of $(i,p),(j,p)$ with $i\ne j$. Assign each pair a bin in a set of size $k$. Require that for any two **different** pairs in the same bin,
$$
c((i,p),(u,q))+c((j,p),(v,q))>0.
$$
This is an ordered test, applied in both directions. It suffices for arbitrary coordinatewise feasibility restrictions.

For any nonnegative real $a,d$ with $ad\ge mk$,
$$
\chi_n\le (nhm+1)h^m(m+a+d)^n,\qquad
\rho\le m+a+d.
$$
In particular $\rho\le m+2\sqrt{mk}$, and $\rho\le3m$ when $k\le m$. The group of each letter can vary freely across the word. The bound covers all words including highly unbalanced ones.

1. For each point separately, place whole groups on two sides, making the absolute difference $D$ of the two totals as small as possible. If $D>0$, any group on the heavy side of positive size $s$ has $s\ge D$, since $0<s<D$ would give $|D-2s|<D$. Set aside $D$ occurrences of one such group. Record the group once per point, using a default when unnecessary. This costs $h^m$.
2. Report the roles of the positions, left, right or set aside. Each side now has $M$ slots. Every point occurs equally often on both sides, and **any** bijection matching equal points pairs distinct groups. We need the same bijection whenever two words have the same report. Sending an unrestricted permutation could cost $M!$.
3. For each fixed role string and lookup, a list of at most $(nhm+1)m^M$ bijections suffices. For a fixed word the point labeling on the right has at most $m^M$ rearrangements. Every attainable labeling has the same number of preimages, by composition with a permutation. A random bijection therefore works with probability at least $m^{-M}$. Each batch of $m^M$ independent tries misses with probability at most $1/2$. Counting lists that miss any of the at most $(hm)^n<2^{nhm+1}$ words proves existence. No efficiency of finding the list is assumed.
4. Send a successful list index, the $M$ bins in left-slot order and the points of the $L$ positions set aside. Equal reports imply identical letters on the latter positions. Each matched pair either agrees or contributes strictly positive cost. Thus different words with equal reports are separated in both directions.
5. The variable factor per role string is $m^L(mk)^M\le m^La^Md^M$. Summing the product of role weights over all strings costs $(m+a+d)^n$. The factor outside this power disappears in the limit with the alphabet fixed.

The argument differs from applying a two-letter packing independently at a predetermined partition of the positions. Most words need not arrive in pairs. A short common list permits a word-dependent partition with a uniform worst-case bound. This is a covering argument, with no bound on the complexity of computing the color of a given word.

## Proof map and checks

* [AnchorOrderGreedy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderGreedy.lean) and [AnchorOrderRoles](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderRoles.lean) prove the balancing step and the equality of the point fibers.
* [AnchorOrderOrbit](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderOrbit.lean) proves `simultaneous` for arbitrary pairs of attainable labelings. [AnchorOrderCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCharge.lean) and [AnchorOrderTogether](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderTogether.lean) prove `Safe.same` for shared reports.
* [AnchorOrderPalette](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderPalette.lean) and [AnchorOrderFiber](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderFiber.lean) count colors on each fiber. [AnchorOrderCovering](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AnchorOrderCovering.lean) proves `Pairing.Safe.covering`, `rates` and `triple`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCovering
lake env python3 -B ../../tools/witness-rigidity/replay.py AnchorOrderCoveringAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/pairing/control.py
~~~

[Declaration audit](../../../../AnchorOrderCoveringAudit.lean) · [Independent check](control.py)

The check enumerates all words of lengths zero through six over three groups and two points. At length six it checks 73,536 admissible matchings of 46,656 words and 78,120 ordered pairs of different words sharing reports, counting each report separately. Erasing any one of the group lookup, the bijection, the bins or the leftover points gives a conflict already at length four. These are failures of those deletions in this encoding.
