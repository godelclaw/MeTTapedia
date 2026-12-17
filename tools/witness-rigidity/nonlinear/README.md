# What does a short witness cost to read and to write?

An exact representation can save almost half its bits by admitting degree-two decoding. Forming that representation can still require degree equal to half the original length. Even when the representation can be chosen by unlimited search, the counting minimum can be unattainable.

This directory contains the finite experiments. The proofs are in [WitnessRigidity](../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under the namespace `Mettapedia.Combinatorics.WitnessRigidity.Observation` unless specified otherwise. Results in the first three sections are checked in Lean. The last section distinguishes finite searches from proofs.

## Four costs of a representation

Let $X$ be the set of possible states and $V$ a family of field-valued readings on them. Write $P_j(V)$ for the span of products of at most $j$ readings, including the empty product. All equalities are on $X$. Choose an injective map $c$ into the binary $k$-cube and write $B$ for its bit readings.

| Quantity | Condition | Lean |
| --- | --- | --- |
| Reconstruction degree $d$ | $V$ lies in $P_d(B)$ | `Decodes` |
| Width at degree $d$ | Least such $k$, or infinity | `width` |
| Encoding degree $e$ | $B$ lies in $P_e(V)$ | `EncodesAt` |
| Validation degree $a$ | One polynomial on the whole code cube is nonzero exactly on the image | `ValidAt` |

The validator may return two different nonzero values on valid words. An indicator validator has a stronger specification. A decoder alone need only be correct on used words.

Four ways to approach the same problem give different information.

* **Polynomial observation spaces.** A decoder maps $P_j(V)$ into $P_{jd}(B)$. Composition multiplies degrees. Thus $\dim P_j(V)\leq\sum_{i=0}^{jd}\binom{k}{i}$. This includes the affine rank bound. Any linear functional annihilating the target space certifies a lower bound against all algorithms with this representation. See [DecoderWidth](../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DecoderWidth.lean) and `DecoderRank`.
* **Conditional affine maps.** One selector bit joins two affine descriptions on the same payload into a quadratic description. Independent products concatenate codes and take the maximum of the two decoder degrees. Joint coding can improve on that sum of widths. See `DecoderBranch`.
* **Compatibility of extensions.** Low-degree descriptions on two punctured cubes sharing one missing point must predict the same value there. That value is determined even when it would be illegal as a code bit. This tests the *encoder*. See `Faces.glue`.
* **Polynomial closure.** Fewer than $2^{k-D}$ unused words force every degree-$D$ identity valid on the code to hold on the entire cube. Apply this to $p(p-1)$ for a decoded bit, to physical relations after substitution, and to the round trip through the encoder. When the respective degrees $2d$, $jd$ and $ed$ are small enough (positive encoder and decoder bounds), this gives a Boolean injection of the full cube into the degree-$j$ closure of the physical states. Counting the available points gives an obstruction. See `DecoderClosure`.

The last two methods examine opposite directions of the same map. None of these operations pays for discovering a code. Degree alone does not count the time needed to evaluate a polynomial.

## An exact separation for two templates

A physical state is either $(x,0)$ or $(0,x)$ with $x$ a nonzero binary word of length $r$. With $r\geq2$, there are $2(2^r-1)$ states. They form the support of the difference of the two empty-block indicators, of degree $r$. The relative weight is $2-2^{1-r}$.

| Resource | Optimum | Scope |
| --- | --- | --- |
| Bits with affine reconstruction | $2r$ | Every field |
| Bits with quadratic reconstruction | $r+1$ | Every field |
| Degree for writing a shortest quadratic code | $r$ | Ternary field, $r\geq5$ |
| Degree for a nonzero test on a shortest quadratic code, minimized over codes | $\lceil r/2\rceil$ | Ternary field |

Each physical bit can change on an edge where every other physical bit stays fixed. This forces the affine width. For the quadratic decoder store the arm $t$ and $x$, then compute $((1-t)x,tx)$. The payload reads linearly as the sum of the two arms. The selector is the nonemptiness test on one arm. It costs degree $r$, since a smaller degree would give incompatible values at the common missing origin. For validation split the payload evenly and add the two nonemptiness tests. Over the ternary field their sum never cancels when either test succeeds. Conversely, squaring any validator gives a Boolean indicator. There are exactly two holes, so the distance bound gives $2a\geq r$.

For an arbitrary shortest code over any field, the cross products of bits on opposite arms vanish. Thus its physical quadratic closure has at most one extra point. There are two holes to fill. The closure argument gives $ed\geq r$ when $0<2d<r$. The sharp ternary result for $d=2$ takes more work.

1. Extend each decoded bit to the full cube. It remains Boolean. Its weight is between $2^{r-1}$ and $2^{r-1}+2$. The first gap in the weight spectrum forces equality at the low end for $r\geq5$. Both holes therefore decode to zero.
2. Some decoded bit distinguishes a pair of complementary valid words. The minimum-support classification for Boolean quadratics then forces two code literals to be one wherever this bit is set. The all-copy alternative is invariant under complementation.
3. On its arm each literal is either constant one or equals that physical bit. A constant literal separates the arms. Otherwise the two literals agree on the first arm and sum to one on the opposite arm. Subtract their sum from one and add twice the physical bit to get the first arm's indicator.

Thus **every** shortest quadratic code makes the selector affine in the combined physical and encoded bits. The same missing-origin argument forces encoding degree at least $r$. See `Faces.affine`, `quadratic`, `valid_iff`, `tradeoff`, `Short.label` and [sharp](../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DecoderSharp.lean).

A useful design consequence is to keep a branch label when it is already known at construction time. Deriving it anew from a finished state can dominate the cost of reading any single field. The minimum code length by itself omits this distinction.

## Exactly where one extra bit stops sufficing

Let $f$ be a nonzero ternary-valued function on $n=d+m$ binary coordinates of degree at most $d$. Write $M=2^m$, $w=|\mathrm{supp}(f)|$ and use the physical bits on its support as readings. The conjecture that $w<2M$ always permits a quadratic decoder of width $m+1$ is false, even for indicators.

* Below $3M/2$, earlier affine stability gives width at most $m+1$. This cutoff is optimal among uniform strict rational cutoffs, by `threshold`.
* **At $3M/2$**, the quadratic width is exactly $m+1$ except when $m=3$ and every affine dependency has zero squared norm over the ternary field. In that case the width is $m+2$. This is an intrinsic test. See [endpoint_width](../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DecoderEndpoint.lean).
* Below $7M/4$ the affine upper bound of $m+2$ always works. Further up, the general affine bound in [the earlier results](../README.md#sharp-stability-all-the-way-up-to-twice-minimum) depends on the deficit from twice minimum.

### How twelve points defeat counting

Use the following five-bit words written as integers and duplicate each bit, giving ten physical coordinates.

```text
1 3 4 10 13 14 16 22 23 24 27 29
```

The indicator has degree seven. For the matrix $H$ with a row of five bits and a constant one at each point, a companion $C$ satisfies $HC^T+CH^T=I$. Every affine dependency $H^T\mu=0$ therefore has $\mu^T\mu=0$. Duplicating columns has no effect on this condition.

Suppose four code bits suffice. Choose an affine $g$ vanishing on the four unused words with $\sum g^2\ne0$. Indeed the five sign columns including the constant satisfy a relation on the holes. They are orthogonal with equal nonzero norms on the full cube. Only a three-term relation could have zero norm. In that event the three signed terms must agree pointwise on the holes, giving a two-term relation instead. Multiply $g$ by parity. Its pairing with every quadratic vanishes by degree. On the used words this gives an affine dependency of nonzero squared norm, a contradiction. See `IsotropicDual.width` and `Twelve.sharp_endpoint`.

### Why the test is sufficient

Project affinely onto $m+2$ coordinates using the earlier stability theory, treating smaller ambient dimensions directly. The signed projection has degree at most two and density $3/8$. Introduce a reference sign to homogenize. The previous classification of signed forms leaves at most six active signs. The reference sign may occupy a slot or lie outside all active slots.

The [certificate generator](endpoint.py) handles 11 forms and 69 slot choices. Small sets admit interpolation. For several twelve-point sets a balanced four-against-four relation realizes the sole quadratic relation of a three-dimensional cube. Four further words complete the code. Some larger cases use two affine charts. Two explicit tables cover the exceptional six-sign geometry and a pinned section with an additional independent bit. Lean verifies the polynomials on every required state, transports them through signed permutations and adds untouched coordinates. If an exceptional pinned section has no extra bit, it has precisely the isotropic dual proved above. See `DecoderPacket` through `DecoderEndpoint`.

In particular, adjoining **one independent bit** to the exceptional twelve-point set leaves its quadratic width at five. This is a strict saving over concatenating optimal codes.

### An obstruction in unbounded dimension

The four-bit test for sum zero modulo three accepts five words. Take three independent copies and append $t$ free bits. Its indicator has exact degree six on $12+t$ bits, so $m=6+t$. The weight is $125\cdot2^t$, strictly below $2M$.

A proposed $(7+t)$-bit code has only $3\cdot2^t$ holes. A decoded complemented physical bit extends to a Boolean quadratic on the full cube. Its weight must lie between $50\cdot2^t$ and $53\cdot2^t$. But the only weight fraction strictly between $3/8$ and $5/8$ for a ternary Boolean quadratic is $1/2$. This follows by splitting a changing bit, bounding the support of its affine difference and counting agreements of the two slices. The interval misses every possibility. See `Indicator.quadratic_bias`, `Five.counterexample` and `Five.amplify`, which allows a general second factor of relative weight strictly between $3/2$ and $8/5$.

## Reproduction and finite evidence

From this directory use Python 3.10 or later with assertions enabled and a C++20 compiler.

```sh
python3 -B endpoint.py
python3 -B conference.py
python3 -B small.py
python3 -B checks.py
g++ -std=c++20 -O2 -Wall -Wextra -Wpedantic separate.cpp -o separate
./separate
```

* `endpoint.py` reconstructs and compares the Lean table byte for byte. `conference.py` solves for the two companion matrices and checks their identities. Neither script is trusted by Lean.
* `checks.py` tests empty and one-bit cases, the two arms through size nine, membership and degree by Möbius inversion, products and all Boolean ternary quadratics through seven variables. There are 8,170 such functions of seven labeled inputs, including those with inactive variables. A Boolean quadratic extends by choosing its lower slice and an affine first difference, keeping exactly the Boolean upper slices.
* `small.py` finds shortest quadratic codes with encoder degree below $r$ for $r=2,3$ and excludes them by exhaustive search for $r=4$. Normalize one hole to zero by complementing bits, then sort the other by permuting bits. These invertible changes preserve both degrees. Enumerate Boolean assignments to pivots of the quadratic evaluation space on used words. The columns of one arm must realize every nonzero pattern exactly once. A partial selection of $s$ columns therefore has $2^{r-s}$ occurrences of each nonzero pattern. Pair complementary arms precisely when the predicted origins of all code bits agree. Explicit solutions are checked again by interpolation.
* `separate.cpp` excludes a five-bit quadratic code for **two** independent five-point tests ($25/16$ of minimum). Six bits work by the three-bit interpolation for each factor. The negative result is a finite C++ computation.

For the last search, a code uses 25 of the 32 words. Translation and permutation reduce all 736,281 anchored seven-hole sets to 1,326 orbits. Take the 16 sign characters of weight at least three. They annihilate exactly the degree-two evaluation space. Quotient their column space by the seven hole columns, so a subset has zero syndrome precisely when its indicator extends quadratically. A five-state factor partitions the 25 words into a center and four leaves of size five each. Each complemented output is the center plus one leaf. Thus the four leaves have equal syndrome. This condition suffices because the whole partition sums to zero and $4=1$ in the field. Enumerate disjoint leaves within syndrome classes. Two factors require two partitions whose every pair of blocks meets in exactly one point. Among 21,692 candidate partitions across the orbits there is no such grid.

For the proof replay, from `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py NonlinearAudit FrequencyAudit ThresholdAudit PacketAudit
```

This recompiles the dependency closure, checks the exported axioms and runs a fresh kernel replay. The full directory audit is described in the [parent guide](../README.md).

## Provenance and limits

[Bennett's extension perspective](https://arxiv.org/abs/2301.12987) motivates tracking what a description permits. [Goertzel's quantale-weakness approach](https://arxiv.org/abs/2510.08814) motivates asking how much of that freedom a bounded observer can exploit. The mathematical hypotheses here are explicit degree and access conditions. The proofs do not assume a general normalization of polynomial-time evidence.

Polynomial spans, interpolation and [finite-degree Zariski closure](https://arxiv.org/abs/2111.05445) are established tools. [Bit-probe data structures](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2017.38) similarly separate storage from query access. A degree bound allows a sum over many monomials, so it need not give a short probe algorithm. The signed extremizers, affine stability, twelve-point support and small signed-form classification come from the earlier WitnessRigidity development.

The contributions here are the joint width and cost analysis, the sharp write bound for arbitrary shortest quadratic codes of the two templates, the isotropic-dual test and complete endpoint classification, and the product obstructions. These are claims about the results proved here, without a claim of priority. The width question further above the endpoint and a general transfer from efficient computation remain open.
