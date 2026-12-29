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

## A single profile for every capacity

To make every request serviceable with $k$ slots per offer, how many new pairs are needed? With insufficient total capacity the answer is infinite. Otherwise the minimum is exactly
$$
\max_{U\subseteq X} \bigl(|U|-k|N(U)|\bigr).
$$
Allowing the empty request set makes this quantity nonnegative. It is also the minimum number of requests one must discard, even if total capacity is insufficient.

[ServiceDefect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceDefect.lean) adds universal slots and identifies the requests consuming them. [ServiceRepair](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceRepair.lean) then lets those requests use any real slot and runs Hall's theorem again. The selected new pairs suffice. Conversely, discarding the requests incident to any proposed changes leaves a feasible instance whenever the changes succeed. These costs count individual pairs. There is no locality or description-length restriction on the edits.

### A canonical price assignment

[ServiceExistence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceExistence.lean) proves existence and uniqueness of rational prices $r_x>0$ for requests and $w_z\ge0$ for offers as soon as every request has a neighbor. There are three laws.

1. An allowed pair satisfies $r_x\le w_z$.
2. Every $U$ satisfies $|U|\le \sum_{z\in N(U)} w_z$.
3. For each function $f$ on prices, $\sum_x f(r_x)=\sum_z w_z f(w_z)$.

In the last identity it suffices to check indicators of individual levels. It says that a level of price $t$ contains $t$ times as many requests as offers. These prices have the interpretation of the minimum neighboring load and the server load in a balanced fractional assignment. [Bernstein, Holm and Rotenberg, Section 3](https://arxiv.org/pdf/1707.06063#page=7) establish uniqueness of balanced server loads. Related [bottleneck decompositions](https://ijcai.org/proceedings/2016/34) use reciprocal ratios. The existence proof here mirrors the density decomposition directly in finite sets. Choose any nonempty family of maximum ratio, assign that price to it and its neighborhood, and recurse after removing both. The residual ratio cannot increase. See [ServiceLevel](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceLevel.lean) and [ServiceBand](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceBand.lean).

### The complete curve

For every nonnegative rational $t$ the exact deficiency is
$$
D(t)=\max_{U\subseteq X}\bigl(|U|-t|N(U)|\bigr)=\sum_z (w_z-t)_+.
$$
The second law gives the upper bound. The set $\{x:r_x>t\}$ attains it by laws 1 and 3. Its neighborhood is exactly $\{z:w_z>t\}$. Every maximizing cut must include all such requests and offers, and cannot use an offer priced strictly below $t$. These conditions, proved in [ServiceProfile](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceProfile.lean) and [ServiceOptimalCut](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceOptimalCut.lean), determine each individual price. [ServiceCurve](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceCurve.lean) connects $D(k)$ to integral repairs and discards.

**Transfer theorem.** When a change of representation only adds matches, the entire rational curve is preserved if and only if every new match still satisfies $r_x\le w_z$ at the old prices. Indeed the three laws survive in that case. If an edge violates the inequality, take any $t$ strictly between its endpoint prices. A maximizing cut in the new relation would have to contain the high request and omit the low offer to attain the old value, which is impossible. See [ServiceInvariant](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceInvariant.lean).

**Independent products.** Both price functions multiply pointwise. For the cover inequality, apply the first bound on each slice and then the second weighted by the first offer price. The other laws follow from multiplication and iterated summation. [ServiceProfileProduct](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceProfileProduct.lean) therefore determines the complete repair curve for each product from the individual prices. It does not require the product to have distinct prices for different pairs of levels.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceExistence
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceExistenceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/service/curve.py
~~~

The control checks 2,793 supported relations, using both largest and smallest maximizing sets in the recursion, direct enumeration of all assignment costs and all cut values at the breakpoints, and 1,323 product profiles. Of 13,797 single-pair extensions, 5,613 changed the curve. **4,110 changes were invisible at every nonnegative integer.** Testing only integral capacities at the original scale does not characterize preservation of the rational curve.

## Detection by repeated integer tests

Fix two finite relations on the same request and offer sets, with the second obtained by adding allowed pairs to the first. Assume every request originally has some offer.

One **test** chooses a repetition count $n$, a positive integer capacity $k$ per offer and an integer budget $b$ for adding individual pairs. The two repeated instances use exactly the same $n,k,b$. A test detects the change if the extended instance can be repaired within budget and the original cannot. Offers and requests are whole words. Both the repairs and the assignments may depend on all coordinates together.

**Theorem.** A detecting test exists precisely under these two conditions on the original profile.

1. Some offer has price greater than one.
2. Some added match $x\to z$ goes strictly downhill, $r_x>w_z$.

When detection is possible, **every sufficiently large repetition count works**, with $k$ and $b$ allowed to depend on that count. See [ServiceDetection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceDetection.lean). There is no bound here on the efficiency of computing a repair or assigning a word.

### Proof

[ServiceRecode](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceRecode.lean) and [ServicePower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServicePower.lean) identify word prices with products of the coordinate prices. If condition 1 fails, all positive integer capacities already suffice. If condition 2 fails, both price functions remain unchanged. These give necessity in [ServiceVisible](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceVisible.lean).

For sufficiency, let $H$ be the maximum offer price. By [ServiceNeighbors](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceNeighbors.lean) every request has a neighbor of equal price, and each positive-price offer has a request of equal price. Moreover $H>|X|/|Z|$, since the mean offer price is $|X|/|Z|$ and at least one price is strictly below $H$.

Take the new pair with prices $a>b$ and append $n$ copies of an original pair at price $H$. For all sufficiently large $n$ an integer $k$ satisfies
$$
\max\{bH^n,(|X|/|Z|)^{n+1}\}<k<aH^n.
$$
[ServicePadding](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServicePadding.lean) proves this by taking the integer just above $(a+b)H^n/2$. This gives enough total capacity, while the extended pair connects a request strictly above $k$ to an offer strictly below $k$. The old deficiency must strictly decrease by [ServiceSeparation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceSeparation.lean). The smaller deficiency is integral and gives the separating edit budget.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceDetection
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceDetectionAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/service/visible.py
~~~

The control evaluates all 13,797 extensions from the previous test using multiplicities of prices through power twelve. It checks integer points adjacent to each breakpoint and the capacity floor. Of these examples, 747 are detected at power one and 4,800 first at power two. The other 8,250 are excluded by the criterion. For example, changing prices $(1,3/2,3/2)$ to $(4/3,4/3,4/3)$ first becomes visible at power two. These counts describe the small test set alone.

## Detection at a specified capacity

Let $R\subseteq R'$ be two match relations as above. Fix a nonnegative rational capacity $k$. Use **only the original prices** to carry out the following test.

1. Choose any nonnegative rational allocation $P$ on $R$ with row sums one and column sums $w_z$. [ServiceScaling](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceScaling.lean) and [ServiceAllocation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceAllocation.lean) construct one by clearing denominators and applying Hall to cloned requests and slots. [ServiceActive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceActive.lean) proves that every positive allocation edge has equal endpoint prices.
2. On offers draw $z\to t$ when some request $x$ sends positive mass to $z$ under $P$ and can use $t$ under $R'$.
3. The deficiency strictly decreases at $k$ exactly when some offer of price **above** $k$ can reach an offer of price **below** $k$.

[ServiceSaturation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceSaturation.lean), [ServiceClosed](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceClosed.lean) and [ServicePath](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServicePath.lean) prove the criterion. Equality of deficiencies forces the neighborhood of a maximizing extended cut to contain every high offer and no low one. Equality in the weighted cover inequality forces inclusion of every positive predecessor, hence closure under the arrows. Conversely, from such a closed set take all its positive predecessors. Their mass equals the total load of the set, and their new neighborhood stays inside it. These requests still attain the old deficiency. This is the closure viewpoint of [minimum cut theory](https://publications.polymtl.ca/5993/1/EP-R-79-15_Picard.pdf) applied to a single balanced allocation across capacities.

For **one new pair** $x\to z$, [ServiceTie](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTie.lean) gives the simpler exact test $r_x>k>w_z$. With several changes, an equality can transmit an improvement. Take four request neighborhoods $\{0\},\{0\},\{1\},\{2,3\}$. The offer prices are $2,1,1/2,1/2$. Add offer 1 to the first row and offer 2 to the third. At capacity one either change alone leaves deficiency one. Together they eliminate it.

### A finite test for each power

For $n$ copies, choose $n$ pairs $(z_i,t_i)$ of offers, with repetitions allowed. A strict decrease occurs exactly when each $t_i$ is reachable from $z_i$ in the single-copy graph and
$$
\prod_i w_{z_i} > k > \prod_i w_{t_i}.
$$
[ServiceArrow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceArrow.lean) makes the allocation a product, so a joint step is precisely a tuple of steps. In [ServiceWalk](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceWalk.lean) every starting offer is positive and admits a self-loop. The walks can therefore wait at the **start** to synchronize, even if a destination has price zero and cannot wait. The criterion includes $k=0$ and zero copies, where strict decrease is impossible. To compare feasible integral repairs, also require $k|Z|^n\ge |X|^n$.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceWalk
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceWalkAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/service/reach.py
~~~

The control checks 60,504 capacity comparisons, using all supported three-by-three relations and their extensions, plus the four-row example. It compares paths with deficiencies computed from both profiles at powers one and two, including price breakpoints and interval interiors. There are 843 extensions tested with two different flow supports. Among the one-copy tests, 163 improvements require a chain and 6,420 require reaching an unused offer.
