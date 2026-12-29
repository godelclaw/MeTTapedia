# Recombining witnesses under an error allowance

The [cut argument](../shared/README.md) for exact computation excludes even a single conflicting edge after exchanging parts of two independent sets. With a linear allowance of conflicts the number created by an exchange matters. We develop a finite probability tool for this purpose.

## The price of depressing a mean

Let $x$ consist of independent uniform coordinates on nonempty finite sets. The real function $f_j$ depends on coordinates $D_j$. Nonnegative weights $w_j$ satisfy $\sum_{j:i\in D_j}w_j\le1$ for every coordinate $i$. With $\Phi(f)=\log\mathbb E e^f$, the finite form of Finner's inequality gives
$$
\Phi\left(\sum_j w_j f_j\right)\le \sum_j w_j\Phi(f_j).
$$
We prove this by eliminating one coordinate at a time. Normalize the affected exponential factors by their means over that coordinate. The mean of their weighted product is at most one by the arithmetic-geometric mean inequality with any slack assigned to the constant one. The other factors remain unchanged. The proof uses the [existing coordinate resampling lemma](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/InterpolationPair.lean).

Take $C$ to be a sum of indicators with each coordinate used by at most $r>0$ of them. Suppose a second law has expectations of nonnegative functions bounded above by $\rho>0$ times their expectations under the original law. Let the original and new means of $C$ be $\mu$ and $\nu$. For any real $t$,
$$
(1-e^{-t})\mu\le t\nu + r\log\rho.
$$
Apply the fractional inequality with weights $1/r$ and functions $-t$ times each indicator. Bound the individual log means by $\log(1+z)\le z$. The new mean enters via Jensen's inequality for the exponential. This is a conditional-mean version of the argument underlying [read-$k$ concentration](https://arxiv.org/abs/1205.1478). For background on the fractional product inequality see the [discussion of Finner's inequality](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i3p54/pdf/#page=8).

## A pair sharing a message

If an input receives one of at most $L$ messages, some class $E$ has probability at least $1/L$. Take two independent draws, viewing their aligned coordinate pairs as the independent input coordinates. Restrict both draws to $E$. The cost satisfies $\rho\le L^2$. The indicators and their dependencies can be chosen **after fixing the class**. In particular taking $t=1/50$, with $L\le2^\ell$, gives
$$
\frac{\mu}{51}\le \frac{\nu}{50}+2r\ell.
$$
Here $\nu$ is the expectation under two independent draws from the same fixed class. The coordinates within either conditioned draw can be highly dependent. This argument requires a bound on the mean over the pair, which can hold even if some individual pairs have large cost.

[ReadProductMean](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductMean.lean) and [ReadProductSlice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductSlice.lean) give the one-coordinate inequalities. [ReadProductStep](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductStep.lean) and [ReadProductFractional](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductFractional.lean) establish the full finite inequality. [ReadProductCondition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductCondition.lean) and [ReadProductLoss](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductLoss.lean) handle the change of law. [ReadProductPairs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductPairs.lean) and [ReadProductRecords](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ReadProductRecords.lean) give the two-copy statement.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ReadProductRecords
lake env python3 -B ../../tools/witness-rigidity/replay.py ReadProductRecordsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/hybrids/means.py
~~~

The control checks 1,200 fractional examples by integer arithmetic, with 1,028 strict inequalities, and 2,457 conditional bounds by high-precision arithmetic. Two copies of the same nonconstant factor with unit weights show why the fractional incidence condition is needed.
