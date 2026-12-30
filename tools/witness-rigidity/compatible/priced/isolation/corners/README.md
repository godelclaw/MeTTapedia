# Local extensions of accepting histories

The [replication bound](../replication/README.md) applies when any inputs passing all the blocks of a record are independent sets. The counting argument actually needs much less. Each record can designate its own family of inputs. It suffices to check extensions of one selected history and exchanges involving **three** selected histories. This is useful when the computation is correct only under a promise. A mixed history can leave the promise.

## Two conditions on a record

A block reads a set of positions and has a pass test. Both the set and the result are fixed by the replies on the set. Fix a family $P$ of words and call a word selected when it belongs to $P$ and all blocks pass on it. Use the graph $G$ of the independence test.

1. For any selected word $x$, every word agreeing with all the replies of $x$ is independent.
2. Take three selected words $x,p,q$ and distinct blocks $a,c$. The replies of $p$ agree with $x$ on the reads of every block except possibly $a$. The replies of $q$ agree with $x$ on the reads of every block except possibly $c$. A word $y$ follows block $a$ of $p$, block $c$ of $q$ and all remaining blocks of $x$. Then $y$ must be independent on the induced graph obtained by deleting the sites read by **both** $a$ and $c$ on $x$.

Here following a block means agreement on all of that block's reads on the specified word. Neither condition requires the new word to belong to $P$. The second condition has three corners of a rectangle of transcripts. It can hold even when arbitrary pairs of observations cannot be combined safely.

For example, consider one edge and two blocks, one reading each endpoint. They always pass. If the selected words are $01,10$, both conditions hold. Combining the first reply of $10$ with the second of $01$ gives the forbidden $11$, but the anchor $00$ needed for this combination is absent. Adding $00$ to the family breaks condition 2 while preserving condition 1.

## Counting theorem

Use the graph, sample law, plentiful inputs, private pool size and charges of the [replication theorem](../replication/README.md#a-charge-on-addresses). If every plentiful independent word is selected by some record on which it fits, then the number of records is strictly greater than
$$
\left(2^{\lfloor n/D\rfloor}\right)^{b+1}.
$$
Here $b$ is the block count, $D$ is the same divisor as in the original proof and $n\ge D^2$. The full host hypotheses are in [PercentCornerCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerCover.lean), theorem `corner_count`. More generally the [mass bound](../replication/README.md#how-much-of-the-distribution-can-fit) holds on any event covered in this way.

### Localizing the matching argument

Freeze the other blocks and the exterior. Write $E$ for the pairs of transcripts occurring on selected inputs of positive mass, and $(A,B)$ for one anchor. Restrict $E$ to
$$
E_x=\{(a,b)\in E:(a,B)\in E,\ (A,b)\in E\}.
$$
Restrict the weights to the corresponding words. The mass of partners of $x$ is unchanged. Each partner was already retained, and the two pairs witnessing partnership were retained as well because $(A,B)\in E$.

Any left transcript in $E_x$ and any right transcript in $E_x$ now have genuine witnesses $p,q$ for condition 2. That condition gives exactly the exchange property needed on edges avoiding the shared anchor sites. The [cleaning and orientation argument](../percent/README.md#paying-for-empty-edges) uses private anchor splits, so every tested edge qualifies. Apply this restriction **inside the partner estimate**. The cubic inequality still uses the original joint law and its price. No lower bound on the mass of $E_x$ is required.

The [skipped-center test](../percent/README.md#skipped-centers) also qualifies. Each arm is private to one anchor block, and both miss the center. For the edge census we can pin every block to the anchor's replies and use condition 1. This preserves all read sets at the anchor, so the charge is unchanged.

### Proof map

* [PercentCornerLaw](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerLaw.lean) defines `Corners`. The earlier global assumption implies these conditions for every $P$.
* [PercentCornerPair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerPair.lean), [PercentCornerView](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerView.lean) and [PercentCornerBound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCornerBound.lean) prove the partner identity, the exchange property after freezing and the bound on partner mass.
* [PercentPartners](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPartners.lean), [PercentSavings](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentSavings.lean), [PercentMatch](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMatch.lean), [PercentExperiment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentExperiment.lean), [PercentDirect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentDirect.lean) and [PercentPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPrice.lean) give the matching estimate. [PercentCenters](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCenters.lean), [PercentStars](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentStars.lean) and [PercentStarPrice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentStarPrice.lean) do the same for skipped centers.
* [PercentFiber](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentFiber.lean), [PercentCharge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCharge.lean), [PercentMass](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMass.lean) and [PercentCover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentCover.lean) assemble the cost and probability bounds. Their original statements follow by specialization.

The proof uses the same deterministic transcript model as the [one-percent argument](../percent/README.md#comparison). The change is in which exchanges have to be certified. The count concerns histories in that model. An unrestricted circuit can reuse bits to check every edge directly.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentCornerCover
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentCornerCoverAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/corners/triples.py
~~~

[Declaration audit](../../../../PercentCornerCoverAudit.lean) · [Independent check](triples.py)

The control tests all 49,392 combinations of two depth-at-most-two three-bit readers without repeated probes on a path, and a nonempty family of inputs independent on one edge. Of 32,548 passing condition 1, exactly 31,208 pass both, while 28,108 permit all mixtures of individually represented transcripts. In 188 trials with a genuine corner the local test holds and the unrestricted mixture test fails. The control checks the partner mass identity with unequal input weights.
