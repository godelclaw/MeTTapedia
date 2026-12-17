# Computing with compatible extensions

Suppose an observer answers many questions about the same input. It can reuse any stored bit. Some answers depend on a hidden string chosen by preprocessing. What has to be preserved when a proof replaces that observer by a cheaper representation?

Two cases give different lower bounds. For membership in a sparse set, preserve the decoder's **whole response as a function of the hidden string**. When the input remains available, **fix one string and count the inputs on which it works simultaneously**. Both methods allow arbitrary reuse of intermediate information. The second leads to an inequality for overlapping groups of observations.

The statements below are proved in [Lean](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) unless described as comparisons, examples or consequences. Names beginning with `Access` and `Graded` refer to modules there. Computations use [checks.py](checks.py).

For readers that combine observations from different blocks by addition, the [exact direct product and equality theorem](parity/README.md) applies. It gives the optimal advice length for ternary affine predictions of parity from eight bits per block onward.

The [joint cost theorem](circuits) lets each stored value feed all later gates and branches. It bounds success by charging excess degree across blocks against one common budget. The same analysis gives exact query depths and a separation of fixed from adaptive ternary affine measurements.

## 1. What must a witness preserve?

Let $S\subseteq X$ be a promise. All inputs have a transcript $c(x)$ and targets $f_i(x)$. On $S$ there is some common $h\in H$ such that

$$
D_i(c(x),h)=f_i(x)\qquad\text{for all }i.
$$

Write $E_T(x)$ for the set of all $h$ that work for questions in $T$. A local certificate of cost $b$ for an observation at $x$ is a polynomial of degree at most $b$ in the permitted readings, nonzero at $x$, whose entire support gives the same observation. Different inputs can use different certificates. Suppose $S$ determines degree $n$, meaning that a polynomial of that degree vanishing on $S$ vanishes everywhere.

**Extension lemma.** Suppose each target costs $a$ and each map $x\mapsto (h\mapsto D_i(c(x),h))$ costs $b$. For $|T|(a+b)\le n$, every $x\in X$ has some $y\in S$ with identical targets and response functions on $T$. In particular $E_T(x)=E_T(y)$.

Multiply the certificates at $x$. Their product has degree at most $n$ and must be nonzero somewhere on $S$. This works over any field and any family of readings. See `AccessLocal` and `AccessExtensions`.

If the targets separate $X$ and $l$ affordable blocks cover the questions, count the transcript once and allow one independent label per block. If every promised input admits at least $w$ full labels, then

$$
|X|w^l\le |\mathrm{im}(c)|\,|H|^l .
$$

Indeed two inputs sharing both the transcript and a tuple of compatible labels agree on every query. Arbitrary nonnegative weights on the tuples are permitted by `Access.mass` in `AccessCapacity`.

### Where weakness enters

[Bennett](https://arxiv.org/abs/2301.12987) counts admissible extensions. Here the worlds are possible labels and the hypotheses are constraints on responses. For [Goertzel's](https://arxiv.org/abs/2510.08814) ordered weights use the existing pair-event construction

$$
s(E)=\bigvee_{u,v\in E}\mu(u)\otimes\mu(v).
$$

If all full extension sets on $S$ meet a threshold, all affordable blocks do so on $X$. Uniform multiplicative weights give the same join for every nonempty set. The corresponding counting invariant is how many **pairwise disjoint** sets can pass. For example, if the set of labels outside $R$ fails, every passing set must meet $R$ and at most $|R|$ can be disjoint. More generally, if nonnegative integer prices total $P$ and every passing set costs at least $w>0$, there can be at most $\lfloor P/w\rfloor$. See `AccessWeights`. A lower bound on the number of labels per input can be used without assigning any weights.

### The sharper counting step

Let $X$ be the $M$-bit cube and each target reveal its corresponding input bit. Suppose there are no $2^{s+1}$ pairwise disjoint full extension sets on $S$. If $(s+1)(a+b)\le n$, then

$$
2^M \le |\mathrm{im}(c)|\, V(M,s),
\qquad V(M,s)=\sum_{j=0}^{\min(M,s)} \binom Mj .
$$

If some fibre of $c$ shattered $s+1$ coordinates, apply the extension lemma to a point for every pattern. All the resulting promised inputs share the same response functions on those coordinates. No label can give two different patterns. The promised inputs therefore yield the forbidden packing. Pajor's form of Sauer–Shelah bounds the size of every fibre. The argument allows the transcripts on the promise to differ after transport. See `AccessShatter`.

With at most $2^k$ transcripts, $M>0$ and $5k+15s\le4M$, this forces $n<(s+1)(a+b)$. The convenient constants follow from $8^M V(M,s)\le9^M8^s$ and $9^5<2^{16}$ in `AccessTradeoff`. In particular $k\le M/2$ and $s\le M/10$ suffice.

## 2. Two computational transfers for sparse sets

Let $S$ consist of sets of size at most $n$ in a universe of size $M$. Its indicator vectors determine degree $n$ by multilinear interpolation. Use $k$ stored bits of degree at most $e$ in the input and $s$ further unrestricted bits. All preprocessing can depend on the input. The public bits need satisfy the degree condition only on $S$. Assume $M>0$ and $5k+15s\le4M$.

**Adaptive bit probes.** A tree of depth at most $d+1$ for each membership query may ask for one stored public bit or test any predicate of the entire extra string at each node. Then

$$
n<\max\{2e,(s+1)(1+2^d e)\}.
$$

If $2e\le n$, the relation $p^2=p$ extends each degree-$e$ public cell to a Boolean function on the cube. At a public node fix its answer and follow only that branch. At a hidden test preserve both continuations. This visits at most $2^d$ public cells across all possible labels. The cost $2^d e$ is sharp for preserving a response function. Use the first $d$ tests to index one of $2^d$ disjoint conjunctions of $e$ bits. At the all-ones input only that input has the same response to every label. An isolating polynomial needs the full degree. See `AccessTree`, `AccessMembership` and `AccessIndex`.

**Dense polynomial readers.** Allow each membership answer to be any degree-$d$ polynomial over $\mathbb F_3$ on all $k+s$ bits, correct on valid encodings, with $d>0$. Put

$$
C(s,d)=\sum_{j=0}^{\min(s,d)} (d-j)\binom sj .
$$

Then $n<(s+1)(1+2eC(s,d))$. In particular for quadratic readers

$$
n<(s+1)(1+2e(s+2)).
$$

Expand in advice monomials. Each coefficient of order $j$ has public degree at most $d-j$ and therefore input degree at most $e(d-j)$. Equality to its current value has a certificate of twice that degree over $\mathbb F_3$. Terms depending only on the advice cost zero.

The response cost $2eC(s,d)$ is exact in general. For each advice monomial of order $j<d$ take two disjoint groups of $d-j$ public cells, each a conjunction of $e$ disjoint bits. Use as coefficient the number of incomplete groups, in $\{0,1,2\}$. The response is identically zero at the all-ones input. To force the same response one must fix every input bit, since vanishing on the advice cube implies all coefficients vanish. See `AccessPolynomial`, `AccessExceptions` and `AccessGroups`.

Thus at $k\le M/2$ and fixed positive $e$, bounded adaptive depth forces $s=\Omega(n)$ and quadratic readers force $s=\Omega(\sqrt n)$. The latter exponent is a lower bound. Sharpness of the response cost leaves the optimum encoding tradeoff open.

## 3. Reading the public input

The identity transcript already has $2^M$ values. The previous counting argument then gives no obstruction. The following method instead permits every public bit and arbitrarily many additional low-degree cells. Fix one value of the shared advice and count its simultaneous agreement set.

Let a row $A$ ask for the product of factors equal to $1$ at bit zero and $r_i$ at bit one, with each $r_i\notin\{0,1\}$. This includes parity in sign form over any field of characteristic different from two. Each row may have its own factors.

**Simultaneous agreement theorem.** On $b$ disjoint rows of length $L$, one degree-$D$ polynomial per row agrees with all the targets on at most

$$
V(L,\lfloor(L+D)/2\rfloor)^b
$$

inputs. Every polynomial may use every input coordinate. This is a joint bound even if the successful inputs are highly correlated.

Here is the key step. In a row $A$, remove a set of factors by multiplying the claimed answer by their inverses. Each inverse is affine on a bit. The product on $T\subseteq A$ now costs at most $D+|A|-|T|$. If $2|T|>|A|+D$, that is cheaper than $|T|$. Its coefficient on the monomial $T$ is $\prod_{i\in T}(r_i-1)\ne0$, so that monomial also becomes cheaper. All its multiples drop as well.

Reduce raw monomials by induction on total degree. Only sets meeting each row $A$ in at most $(|A|+D_A)/2$ locations survive. Their number bounds the dimension of all functions on the agreement set by interpolation. This proof works for arbitrary overlapping rows. Disjoint rows give the displayed product. See `AccessDrops`, `AccessPhase` and `AccessProduct`.

If $s$ advice bits are available, at least one of $2^s$ strings must work on every input. Hence

$$
2^{Lb}\le 2^s V(L,\lfloor(L+D)/2\rfloor)^b .
$$

At public probe depth $q$ into arbitrary Boolean cells of degree at most $e$, take $D=qe$. After fixing the advice, public probes add at most $e$ to the answer degree and advice tests cost zero. The statement includes unlimited reuse, arbitrary order and any number of hidden tests. See `Access.public_probes` in `AccessPublic`. For a restricted promise replace the left side by its cardinality. A weighted version sums successes across labels. The same bound on the number of successes holds for each fixing of random coins in a randomized scheme, hence also for the expectation, counting success on **all** rows together.

### Comparison with an existing formal bound

[CSLib Frontier's direct-product theorem](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Smolensky/DirectProduct.html) counts sets whose *sum* of positive excesses above $\lfloor L/2\rfloor$ is at most $bD$. Our separate caps imply that aggregate constraint. The table evaluates both counting expressions, divided by $2^{Lb}$, with the same parameters.

| $L$ | $D$ | $b$ | Aggregate | Separate | Ratio |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 2 | 1 | 0.5625 | 1.78 |
| 15 | 2 | 8 | 0.97835 | 0.05531 | 17.69 |
| 63 | 4 | 8 | 0.98688 | 0.05299 | 18.62 |
| 255 | 4 | 32 | 0.75737 | $7.4911\cdot10^{-8}$ | $1.0110\cdot10^7$ |
| 63 | 63 | 3 | 1 | 1 | 1 |

These are upper bounds. For the fourth row they force at least 24 bits of shared advice for perfect answers, since $2^{23}$ copies of the smaller fraction still sum to less than one. Exhaustive enumeration over $\mathbb F_3$ for two rows of length two gives $9/16$, attaining the new bound. For two rows of length three the exact affine optimum is $36/64$, below the $49/64$ upper bound.

## 4. A graded form of Shearer's inequality

Let $v_i$ be arbitrary field-valued readings on a common finite domain. Assign nonnegative integer costs to the readings and add costs in products. Write $U_j(A)$ for the span of products of cost at most $j$ using only readings in $A$, and $U_{<j}$ for the span of **all** products of cost strictly below $j$. Define

$$
p_d(A)=\sum_{j=0}^d \dim\left( (U_j(A)+U_{<j})/U_{<j}\right).
$$

For any family of views $A_b$ in which each reading occurs at least $r>0$ times,

$$
\boxed{(\dim U_d(\mathrm{all}))^r \le \prod_b p_d(A_b).}
$$

Repeated views give rational fractional covers by clearing denominators. If the readings separate inputs and the budget suffices for interpolation, the left side is the $r$th power of the number of inputs. At ordinary unit cost each profile is bounded by the local rank at $d$. Cheap global representations can lower this factor further.

**Proof.** Order monomials by cost with degree-lexicographic tie breaking. Keep the evaluations independent of all earlier evaluations. This gives a basis at every budget, even with zero-cost variables. Every divisor of a retained monomial is retained, since a dependence on earlier monomials would multiply to such a dependence for the original one. Project its exponent vector onto a view. The different projected monomials at level $j$ are independent modulo $U_{<j}$, by taking the last term of a putative dependence. The count of projected vectors is therefore at most $p_d(A)$. Apply Shearer's inequality to the exponent vectors. See `GradedOrder`, `GradedStandard`, `GradedCover` and `GradedUnit`. The finite covering inequality itself is proved by conditioning in `AccessMean` and `AccessShearer`.

**Local calculation**

Suppose a linear map takes an auxiliary space $P_j$ onto a space containing $U_j(A)$ and sends $Q_j$ into $U_{<j}$. Its contribution at level $j$ is at most $\dim P_j-\dim(P_j\cap Q_j)$. This lets one calculate with local functions before knowing the joint agreement set. See `GradedTransfer.direct`.

At unit cost one inclusion $U_{t+1}(A)\subseteq U_{\le t}(\mathrm{all})$ suffices to cut off every higher contribution by multiplication. The factor for $A$ is then at most $\dim U_t(A)$, hence at most $V(|A|,t)$ for Boolean inputs. See `GradedCutoff` and `GradedBits`. The multiplicative test above gives $t=\lfloor(|A|+D_A)/2\rfloor$. For a test $h$ such that every local function admits the form $a+h b$ with $a,b$ of degree at most $m$, a degree-$D$ global answer gives $t=m+D$. Majority on $2m+1$ bits has this property over every field by interpolation on the two opposite balls. See `GradedPhase` and `GradedVersatile`.

**Finite control**

Take four independent bits and add two cells for the ANDs of the first and second pairs. Group the six readings into the two input pairs and the pair of answers. At unit cost the raw ranks are $(4,4,4)$ and the profiles are $(3,3,4)$. Each AND is a degree-two reading computed in one step elsewhere. Covering by the three complements of the groups gives multiplicity two, raw ranks $(8,8,16)$ and profiles $(8,8,9)$. Charging two for the ANDs restores the raw ranks.

## 5. Scope, provenance and use

The [bit-probe literature](https://epubs.siam.org/doi/10.1137/090766619) studies storage with bounded reads. [Gál and Miltersen](https://tidsskrift.dk/brics/article/view/21816) give systematic lower bounds, including the use of block parity for prefix queries. Our sparse membership result additionally limits the degrees of the public storage cells and singles out the exceptions. Our public-input result allows a store of arbitrary length subject to a degree bound on the cells. Different restrictions give different lower bounds.

The polynomial argument uses [Smolensky's dimension method](https://www.cs.toronto.edu/tss/files/papers/Smolensky.pdf), standard monomials, and the classical covering and shattering inequalities. The local splitting condition is adapted from versatility as used in [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola](https://eccc.weizmann.ac.il/report/2026/208/). Their AI-assisted work proves correlation bounds against XORs of copies. Here simultaneous agreement permits one polynomial per question. The per-row phase reduction gives a verifiable strengthening of the displayed CSLib counting bound. The cost of the full response, the disjoint-extension packing criterion and the graded covering argument are the constructions developed here. No claim of historical priority is needed for these comparisons.

**What this transfers to P versus NP**

The proofs replace an assumed conversion from computation to evidence by actual simulations for adaptive probes and for bounded polynomial readers. An ordinary algorithm can access the entire public input. A shared circuit may compute a high-degree feature once and feed it to many outputs. A change of coordinates can expose a whole parity as a single bit. Its degree in the original coordinates must still be paid for these results to apply. A fast XOR tree itself computes parity in logarithmic depth with linear size. The theorems supply no bound of the required kind for all polynomial-time algorithms on a hard decision or search task. They give no separation.

**Design implication**

Cache the function from the remaining choices to an answer when a later step can still change those choices. A single observed answer loses that information. If only a few coefficients depend on the public store, invalidate on changes to those coefficients. The cost of maintaining them belongs to the writer.

Run `python3 -B checks.py` here for all finite examples. The script also checks every subset of the three-bit cube with three price schedules, including free readings. From `lean/mettapedia` use `lake env python3 -B ../../tools/witness-rigidity/replay.py AccessAudit PublicAudit GradedAudit` for isolated compilation, axiom checks and kernel replay.
