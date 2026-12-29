# Changing the price of simultaneous service

When every input must get an acceptable output, how many new input-output pairs would lower the worst congestion? Consider a finite relation on requests $X$ and offers $Z$. Any request can use any single one of its neighbors. Assume every request has a neighbor and $X$ is nonempty.

Write $\rho=p/q$ for the [exact reuse price](../coupling/README.md#the-exact-price-of-a-change-of-representation). A set of requests $U$ is **tight** when $q|U|=p|N(U)|$, including the empty set. An **atom** is an inclusion-minimal nonempty tight set.

## Strict decrease

**Theorem.** A strict decrease is possible with at most $k$ new pairs exactly when
$$
q|X| < p|Z| \quad\text{and}\quad \#\text{atoms}\le k .
$$

This concerns the exact ratio. Its ceiling may stay fixed. New pairs may join arbitrary requests and offers. A pair added to a compressed description might stand for many such changes.

[ServiceTight](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTight.lean) proves that tight sets are closed under union and intersection by the submodularity of neighborhood size. Thus atoms are disjoint. A strict decrease must add a neighbor to every atom. Conversely the union of **all** tight sets misses some offer, since otherwise the ratio could not exceed $|X|/|Z|$. Choose that one offer and join it to a representative request of each atom. Every nonempty tight set gains a new neighbor. No slack set can become tight at the old price. See [ServiceAtoms](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceAtoms.lean), [ServiceExtension](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceExtension.lean) and [ServiceStrict](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceStrict.lean).

For instance, take two pairs of requests, each pair sharing one offer of its own. Add a third unused offer. The exact price is two. Each pair is an atom. At least two new request-offer pairs are required to lower that price, even though a single offer can serve as the common destination.

## Independent products

A pair of requests is served by a pair of offers if each coordinate can be served. The prices multiply. The additional question is which subsets attain the product price.

* [ServiceSlices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceSlices.lean) and [ServiceTwoSteps](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTwoSteps.lean) show that a subset of the product is tight exactly when every row and every column is tight in the appropriate factor.
* [ServiceClosure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceClosure.lean) associates to a request the smallest tight set containing it, or the empty set if none exists. These sets record the implications between requests in all tight families.
* [ServiceLaw](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceLaw.lean) proves that these smallest sets multiply as Cartesian products. Every tight set is a union of such rectangles and may have a nonrectangular shape.
* [ServiceRectangles](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceRectangles.lean) and [ServiceAtomProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceAtomProduct.lean) show that the atoms are precisely the products of atoms. The minimum positive improvement costs multiply when both factors admit a strict improvement. If only one does, the product still admits an improvement, with cost given by the product of the two atom counts.

To see the slice criterion, first replace each request in the first coordinate by its whole neighborhood, keeping the second coordinate fixed. Repeat in the second coordinate. Equality between the initial and final counts forces equality in the first step, hence on every first-coordinate slice. Reversing the order gives the other slices. Conversely each second-step slice is a union of tight slices, hence tight.

For context, [Picard and Queyranne](https://publications.polymtl.ca/5993/1/EP-R-79-15_Picard.pdf) describe all minimum cuts using closures. At price $p/q$ the corresponding network here has source capacities $q$, sink capacities $p$ and arbitrarily large capacities on allowed pairs. A request set $U$ gives a cut of capacity $q(|X|-|U|)+p|N(U)|$. The direct tight-set proof tracks exactly how those closures behave under independent repetition and how many individual pair additions change the optimum.

## Checks

From the Lean project directory run

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceLaw
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceLawAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/service/atoms.py
~~~

The control evaluates 2,793 supported relations. It finds 1,269 already at baseline and 1,524 admitting a strict decrease, including 24 requiring several new pairs. It also checks 87,808 product subsets and finds 396 nonrectangular tight sets. The three-by-three identity relation supplies a separating case for the latter test. The two-by-three and three-by-two products alone yielded only rectangular tight sets.
