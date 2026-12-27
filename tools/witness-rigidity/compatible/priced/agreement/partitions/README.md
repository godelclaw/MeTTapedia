# Which partitions allow every balanced network to glue?

A request has a prescribed distribution on a finite answer set. A link between two requests asks that their answers fall in the same block of a specified partition. Different links may use different partitions. For instance, two displays might have to agree on a colour, two others on a temperature band. Each link has an elementary necessary condition. The masses of every block must match at its ends.

**One test decides whether this always suffices.** Give each unordered pair of answers its own request, supported uniformly on that pair. Link $\{x,y\}$ and $\{x,z\}$ by every partition identifying $y$ with $z$. All these links are locally feasible. Ask for just one legal selection of a member of each pair.

[BlockGluingUniversal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BlockGluingUniversal.lean) and [BlockGluingSelector](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BlockGluingSelector.lean) prove the equivalence of four statements about the family of partitions.

1. The test with $\binom n2$ requests admits a legal selection.
2. Some order of the answers makes every block an interval.
3. In every finite balanced network, one can select a legal tuple from the positive supports.
4. In every finite balanced network, one joint law on legal tuples realizes **all** the given single-request distributions.

The equivalence holds for nonnegative masses in a linearly ordered abelian group with any fixed total $d+d$ for $d>0$. This includes probability laws. The forward construction from an order works at every nonnegative total. The family of equivalence relations and the set of links can be infinite. Arbitrary directions, parallel constraints and loops are allowed. A family failing the universal test can still have solutions on specific data.

## Why one choice determines the answer

Orient each pair towards its selected answer. If $x$ is outside a block containing $y,z$, the link between the two pairs in the test forces the same comparison of $x$ with $y$ and $z$. Thus every block is a module of the tournament. The tournament may contain directed cycles.

[TournamentOrderLayout](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TournamentOrderLayout.lean) orders the vertices recursively around a pivot, separating those beating it from those losing to it. A module omitting the pivot lies entirely on one side. A module containing the pivot occupies a suffix of the first side, the pivot and a prefix of the second. The proof maintains the orientation of every uniformly directed cut under the recursion.

In the resulting order, cumulative mass agrees at both ends of each block. Sampling every request at the same quantile makes the two answers land in that block together. The finite [quantile construction](../quantile) needs no division. Conversely any joint law restricts to local couplings, and each local coupling forces balance. These last two equivalences for a given common order are `joint_iff_local` and `joint_iff_equal`.

## Hierarchies and limits

[TournamentOrderLaminar](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TournamentOrderLaminar.lean) builds the tournament for a laminar family by comparing the two sets formed by each answer and all clusters containing it but missing its rival. Any fixed numbering of subsets suffices. The two sets are constant as the rival varies in a block outside the first answer.

[BlockGluingHierarchy](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BlockGluingHierarchy.lean) applies this to the existing [hierarchical choice rule](../../../hierarchical-choice). The threshold partitions of a hierarchical answer price are laminar. The request prices can be asymmetric and arbitrary. If the rows respect unary acceptance, balance at each requested threshold is necessary and sufficient for a joint law of legal deterministic rules.

Two separate failures matter.

* In `Crossing`, three requests each have two answers distinguished by a bit and tagged by the request. One partition reads the bit. A second flips it on the last tag. With fair bits, every link separately works. The three links together force $x=y=z$ and $x\ne z$. Even a supported selection fails.
* In `Correlations`, a single unrestricted block allows every triple. Prescribing **pair laws** that always disagree is impossible. The sum of the three agreement masses is at least the total mass. The six equally weighted binary triples with exactly one exceptional coordinate attain equality with all three agreement probabilities $1/3$. Even the best simultaneous approximation in maximum disagreement deficit costs one third.

## Prior work and verification

The order problem is the consecutive-ones property. Compare [McConnell's incompatibility graph](https://www.cs.colostate.edu/pubserv/pubs/McConnell-rmm-mcconnellSODA04.pdf#page=8) and the [later odd-cycle bound](https://arxiv.org/abs/1109.0562). The choice is a conservative symmetric binary operation, related to [basic LP exactness](https://arxiv.org/abs/1311.4219). Here the equivalence includes extension of the *given* marginals and an explicit two-answer obstruction. It supplies no bound for general circuit size or for P versus NP.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BlockGluingCorrelations
lake env python3 -B ../../tools/witness-rigidity/replay.py TournamentOrderAudit BlockGluingAudit
```

From this directory run `python3 -B check.py`. The control tries all pair choices, using even the links between disjoint pairs when their projected distributions match. It independently searches all orders. On four answers the tests agree on all 32,768 families, with 2,072 passing. On five answers they agree on all 23,479 families of at most three partitions, with 13,244 passing. The control checks the recursive order against every subset of every six-vertex tournament and tests both triangle examples.
