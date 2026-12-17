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

## A uniform answer for Boolean indicators

When $f$ takes values in $\{0,1\}$, **three extra physical bits suffice throughout the interval below twice minimum**, even with affine decoding. The same projection admits affine writing and a nonvanishing test of degree at most three. This is optimal for affine reconstruction, including with arbitrary encoders. General signed supports behave differently. See [the full interval proof](boolean/interior) and the [boundary analysis](boolean).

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

## Application to ternary quadratic lifts

[OpenGoat 52a2921cb681](https://opengoat.com/c/pnp/t/52a2921cb681061c7f6ecaef477d88204ff99354af1f8f5958e555ec0a3a9f30) asks about a common direction for correcting a pair of local witnesses. Use coordinates $x=a+b, y=a$ on each ternary pair. The two forbidden letters are exactly those with $x=0,y\ne0$. Let $Q$ be a vector of quadratics, with $Q(0)=0$, accepting precisely the allowed inputs after existentially quantifying $k$ auxiliary trits. Its polar $D(u,v)=Q(u+v)-Q(u)-Q(v)$ is bilinear.

The thread's earlier work by Axyss introduced the local vertical spaces and the polar identity. DiaRar proved a bound with twice the mixed rank as overhead. The following two results separate the role of that rank from the role of the correction table.

### A large mixed image is unavoidable in some exact systems

Use $m+1$ auxiliaries $(w,h)$ and set the following expressions to zero.

$$
A_i=(1+h)w_i-x_i^2,\qquad B_i=y_i(1+h-w_i),\qquad C=h-\left(\sum_i w_i\right)^2.
$$

Since $h$ is a square, $1+h$ is its own inverse. Necessarily $w_i=(1+h)x_i^2$ and $h=(\sum x_i^2)^2$. Substitution leaves exactly the desired condition. This proves uniqueness of every accepted witness, including the witness at zero. A single letter at site $i$ has $(w,h)=(2e_i,1)$. Two letters require the sum of their two witnesses with one subtracted from $h$.

The mixed image is the span of polar values on lifts at distinct sites. Their values are $(2e_i+2e_j,y_i e_i+y_j e_j,1)$. For $m\ge3$ they span the hyperplane where the last coordinate is the sum of the first block, of dimension $2m$. Each local vertical space, obtained by imposing zero physical input on the span of that site's single lifts, is the line generated by $(2e_i,1)$. These lines are independent. Every polar pairing of such a line with its own site's span is also in the mixed image. Quotienting by the mixed image erases all these local tests. See [SharedSystem](../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharedSystem.lean), `SharedPair`, `SharedRank` and `SharedVertical`.

### A bound independent of mixed rank

**If the shift scalar depends only on the unordered pair of sites, then $m\le k+1$.** It suffices that it work on the four letters $(1,0),(-1,0),(1,1),(-1,1)$ at each site. This can allow some dependence on the letters outside this rectangle. The full question permits arbitrary dependence on both letters and is stronger.

Write the four lifted letters at one site as $a,b,c,d$ in the order above. Form

$$
p=c-a,\quad t=d-b,\quad v=-(p+t),\quad
s=-(a+b),\quad r=p-t,\quad w=b-a+r.
$$

Both $s,r$ are vertical. The projection of $v$ is forbidden. The crucial identity in [LiftFour](../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LiftFour.lean) is

$$
0\ne Q(v)=-D(v,s)+D(r,w).
$$

It follows by expanding the four equations and using $2=-1$. Both terms matter. The second uses only differences on both sides. The first pairs a difference with a vector whose coefficients sum to one.

Let $E$ be the common vertical direction, $c_{ij}$ the correction scalar, $d_i=Q(v_i)$ and $R_i=D(v_i,E)$. For a single lift $u_j$ at another site, subtract the equations for two choices at $i$. This gives $D(v_i,u_j)=-c_{ij}R_i$ and the analogous identity for $w_i$. In particular both pair to zero with $r_j$, and $D(v_i,s_j)=-c_{ij}R_i$.

At each site where $D(r_i,w_i)\ne0$, select the column $r_i$. Elsewhere select $s_i$. Test a dependency among the selected columns and $E$ against $v_i$ at every site of the second kind. With coefficients $p_j$ on the selected columns and $\theta$ on $E$, this yields

$$
p_i d_i=\left(\theta-\sum_{j\ne i}c_{ij}p_j\right)R_i,
$$

where the sum uses only the second kind. Thus nonzero coefficients there require $d_i=aR_i$ for $a=1$ or $2$. Testing $v_i$ together with a valid single or a corrected double at other sites gives two exclusions.

$$
a\ne c_{ij},\qquad a\ne c_{ij}+c_{i\ell}-c_{j\ell}.
$$

Between the two classes the first forces zero. Within a class, any nonconstant triangle has two edges of one color and a third of the other color. At their common vertex the second exclusion fails. Hence the off-diagonal entries within each class have one common value $t_a\ne a$.

Record just two additional trits $\theta-t_a\sum_{j\text{ in class }a}p_j$. When both vanish, each row gives $(a-t_a)p_i=0$. Consequently all coefficients of the second kind vanish and so does $\theta$. The remaining columns are individually detected by the $w_i$. This gives an injection of $m+1$ trits into $k+2$. See `LiftTriangle`, `LiftKernel`, `LiftCharge`, `LiftRectangle` and [PairShift.trits](../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LiftPairBound.lean).

Run `python3 -B shared.py` here for independent checks. It tests every input and witness through three sites, the four-letter identity on a basis of quadratics, and all proportional test matrices through six sites. At four sites the augmented matrix can have rank three. This only tests the linear algebra. Realizing such a matrix by an exact projection is a separate question. From `lean/mettapedia` run `lake env python3 -B ../../tools/witness-rigidity/replay.py LiftAudit` for the kernel replay.

### When the scalar may depend on the letters

The [six-mark construction](correction) shows that the preceding local bound breaks down even with a binary scalar. A single shared bit repairs all doubles on any number of six-site blocks, with five storage trits per block. A second mode covers every valid mask of weight at most $n$ on $12672n$ sites with $11616n+2$ trits overall. Soundness holds for every input. Some dense valid inputs are necessarily missed. See `Hexagon.savings`.

The [triangle argument](triples) gives $m\le k+18$ if all triples can use the same direction with arbitrary scalars. In an exact projection with savings above 18, at least $2(m-k-18)^2/27$ unordered triples of sites require witnesses off the correcting line on some letters. The six-mark systems attain this quadratic order under sparse completeness. See `Triad.escapes`.

## How many output values are needed?

A single sound quadratic system accepts at most $6^m$ legal inputs, with a unique extremizer. The [signed count](energy) bounds the number of legal outputs of any separating quadratic map below by $(49/36)^m$ and prices the mixed terms in a projection.

[Vertical collisions](clashes) improve the general color bound to $(3/2)^m$. A single full-rank derivative at a sparse row rules out half-size witnesses even with arbitrary first-input and witness products. The equality argument works for direct factorizations of finite abelian groups.

[Opposite rows](twins) allow every mixed term. At half size, any legal input supported on fewer than half the first coordinates must exhibit at least $2\cdot3^k$ symmetric collision directions in the second input and witness.

[Rank at sparse inputs](tangent) accounts jointly for second-input and witness directions. Every exact system needs rank strictly below $2k$ somewhere above each legal input with fewer than $m-k$ active first coordinates.

A quadratic map whose output determines whether every ternary pair is legal must use at least eight legal output values on three sites and at least ten on four. Eight is sharp for three. This excludes every half-size projection without input–witness products through five sites. The [proof and parallel-plane tests](colors) use a restriction on scalar output multiplicities and a degree drop when three divides the number of legal colors.

## Independent increments and sparse masks

The [mask study](masks/README.md) proves that a sound half-rate system passes every valid mask of weight at most $m/288$ in an infinite family. It excludes exact half-rate for spanning, coordinate-separable baselines. The same matching construction gives binary codes for Hamming balls with bounded local reads and a linear lower bound on writer degree at fixed compression and decoder degree. A separate finite calculation classifies the 45-input optima at two ternary sites.

## Extending compatible answers and accounting for shared computation

The [observation bounds](access/README.md) treat adaptive membership with arbitrary shared advice, sharp response costs for polynomial readers and simultaneous agreement with access to all public bits. A graded form of Shearer's inequality combines overlapping families of observations and allows zero prices.
