# Difference classes and balanced graph designs

The [capped array problem](../spread/README.md#a-quadratic-lower-bound-in-the-transition-region) calls for a collection of blocks of column groups. The groups in each block play two different roles. To control the incidence of every group we use translations of a single labelled pattern.

## Prescribing differences by a second moment

In a field of size $P$, call a difference class $C$ regular at scale $d$ if

* $0\notin C$ and $d|C|\ge 2P$,
* at least $|C|$ different nonzero scalars preserve $C$ under multiplication.

On a set of $v$ vertices prescribe such a class $C_{ij}$ for each ordered pair with $-C_{ij}=C_{ji}$. Diagonal classes may be filled in arbitrarily subject to these conventions. If
$$
P>v d^{2v+2},
$$
there is an injective placement $f$ with $f(j)-f(i)\in C_{ij}$ for every distinct $i,j$.

For a test set $A$, write $N(x)=|A\cap(x+C)|$. Then
$$
\sum_x(PN(x)-|A||C|)^2\le P^3|A|.
$$
To see this, average the square over **all** affine maps $z\mapsto az+x$, counting hits with multiplicities. Allowing $a=0$ gives pairwise independent uniform evaluations at any two distinct points. The sum of squared centered counts scaled by $P^2$ over these $P^2$ maps is at most $P^3|A||C|$. The stabilizing scalars alone contribute at least $|C|$ copies of the displayed sum.

Hence at most $d^2 P/|A|$ shifts have $dN(x)<|A|$ for nonempty $A$. After placing $k$ vertices, keep at least $P/d^k$ choices per remaining vertex. The next choice must avoid at most $vd^{k+2}$ bad shifts, one exceptional set for each future vertex. This preserves the invariant. The exclusion of zero enforces injectivity.

For multiplicative cosets this belongs to the method of prescribed cyclotomic differences. See [Buratti, Theorem 4, on Wilson's lemma](https://www.sciencedirect.com/science/article/pii/0012365X9400198R/pdf#page=2). The proof here uses only the scalar stabilizer and a numerical size bound. The threshold is deliberately coarse.

### Verification

* [ArrayDesignPair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayDesignPair.lean) and [ArrayDesignMoment](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayDesignMoment.lean) prove `off_diag` and `moment`.
* [ArrayDesignStabilizer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayDesignStabilizer.lean) and [ArrayDesignTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayDesignTail.lean) prove `Regular.variance`, `Regular.tail` and `Regular.small`.
* [ArrayDesignChoice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayDesignChoice.lean) and [ArrayDesignEmbedding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ArrayDesignEmbedding.lean) give `Template.step`, `Template.embed` and `Template.realize`.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ArrayDesignEmbedding
lake env python3 -B ../../tools/witness-rigidity/replay.py ArrayDesignEmbeddingAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/design/shifts.py
~~~

[Declaration audit](../../../../ArrayDesignEmbeddingAudit.lean) · [Independent check](shifts.py)

The control counts 268,024 tests of 68 cosets. Quadratic residues and nonresidues realize six of the eight triangle patterns modulo five and all eight modulo thirteen. With the scalar hypothesis removed, $C=A=\{1,\ldots,26\}$ modulo 53 gives $8\,718\,606>3\,870\,802$ in the variance test.
