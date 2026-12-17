# What can one shared gate buy?

Suppose a circuit answers many questions about the same public input. A gate can feed every answer, and a branch can change the entire circuit that runs next. Counting a gate separately for each answer throws away the distinction between doing work once and repeating it.

We prove three results in [Lean](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity).

* **One charge for a shared gate.** In a product of any subset of the answers, the degree overhead of a stored gate of degree $r+1$ taking at most $s+1$ values is at most $sr$ regardless of fanout. For disjoint parities there is an exact cost theorem and a quantitative bound with advice.
* **Fixed measurements.** For $m$ pairs of bits, measure arbitrary ternary affine forms, then use an arbitrary affine answer in all the original bits at each transcript. Computing the $m$ two-bit parities needs exactly $m$ fixed measurements. The lower bound applies to any choice of one genuinely interacting two-bit function per pair.
* **Adaptive measurements.** Two adaptive forms suffice on three pairs, with the same affine terminal rule. In general $\lceil m\log_3 2\rceil+2$ suffice. There is also an exact depth theorem for parities on longer blocks when the difference between block length and terminal degree is even.

A short protocol can therefore need a longer fixed sketch even when every reader retains access to every public bit. Neither the additive gate bound nor the query bounds give a separation of P from NP.

## 1. Substituting shared gates

Write $P_d(V)$ for the span of products of at most $d$ readings from $V$, including constants. Work over any field. A state of the computation has a current promise $S$, the inputs that reached it, and current readings $V$. Equality is required only on $S$. The input readings remain available. Let $w_b$ be the permitted degree for terminal answer $b$.

| Operation | Cost on this path |
| --- | ---: |
| Store one more reading of degree at most $r+1$ and at most $s+1$ values on $S$ | $sr$ |
| Branch on a reading of degree at most $r$ and at most $s+1$ values on $S$ | $sr$ |
| Return each answer from $P_{w_b}(V)$ | 0 |

Use the maximum total cost $C$ over paths. The size of an expanded tree, the dimension of a polynomial space and the time needed to evaluate an arbitrary member of that space are separate resources. The cost here measures a degree bound. It can be bounded by ordinary circuit resources in the applications below.

**Joint substitution theorem.** For every subset $T$ of outputs, the product of those outputs belongs, on the initial promise, to the original observation space at degree

$$
C + \sum_{b\in T} w_b .
$$

At a leaf this follows by multiplication. At a branch, interpolate the indicator of each child by multiplying one normalized difference for each other possible value, then sum the child representatives times those indicators. The extra degree is at most $sr$.

For a stored gate $g$, take a monomial of length $d$ in the expanded readings and suppose $n$ factors use $g$. If $n\le s$, substitute directly. If $n>s$, use interpolation of the power $g^n$ on its actual range. The cost is at most

$$
d-n+\min(n,s)(r+1)\le d+sr.
$$

This proves the claim by linearity and reverse induction. It works even when an intermediate result is reused inside another shared computation. See `Circuit.Fits.test`, `Circuit.reuse` and `Circuit.Runs.joint`.

**Transfers.** A multiplication of two affine readings over the ternary field costs at most two, and at most one if its output takes at most two values on the current promise. Affine rewrites are free. Thus a straight-line circuit with $g$ multiplication gates and arbitrary sharing has $C\le 2g$. Boolean products over the binary field cost one. A depth-$q$ ternary affine decision tree has $C\le2q$. A circuit with at most $g$ multiplications and $q$ such probes per path has $C\le2(g+q)$. A fixed advice label may change all the forms and the tree. Each label is analyzed on its own success set.

## 2. Simultaneous tests with one common budget

Use $m$ disjoint blocks of $L$ bits. For each block ask for the product of its signs $(-1)^{x_i}$ over a field of odd characteristic. For a set $U$ of bit positions let $u_b$ count its positions in block $b$. On any promise of correct answers with cost $C$, the number of distinct inputs is at most

$$
N(C,w)=\#\left\{U:\ \sum_b (2u_b-L-w_b)_+\le C\right\}.
$$

Here $z_+=\max(z,0)$. This is an upper bound on the number of successes. Its value need not be attainable.

**Derivation.** On the promise, select a polynomial basis in order of increasing degree from the squarefree bit monomials. A monomial in positions $U$ cannot survive if its value is a linear combination of lower-degree monomials. Suppose the product of the signs in a set $A$ has a degree-$d$ description. Multiply by the signs in $A\setminus U$ to recover the product on $A\cap U$. Its highest term has nonzero coefficient. If $2|U\cap A|>|A|+d$, this expresses the highest term at lower degree, and multiplication drops the monomial on $U$ as well.

Apply this to every union of blocks indexed by $T$. Joint substitution forces

$$
\sum_{b\in T}(2u_b-L-w_b)\le C
$$

for every $T$ simultaneously. Maximizing the left side proves the formula. This uses the positive part **before** summing. Spare capacity in one block cannot pay another block's excess. One can count $N$ by multiplying the polynomials
$\sum_{i=0}^L\binom Li z^{(2i-L-w_b)_+}$ and keeping coefficients through $C$.

**Overlaps and extension sets.** With arbitrary nonzero phase factors on bits, multiply the factors across the chosen outputs at each bit. Use as $A$ exactly the bits at which the product differs from one. The degree argument divides out the removed factors, using one affine reading for each inverse. This gives a capacity $N_h$ for each circuit $h$. If $E(x)$ is the set of labels answering all questions correctly at $x$, then for arbitrary nonnegative integer prices $p_h$,

$$
\sum_x\sum_{h\in E(x)}p_h\le\sum_h p_h N_h.
$$

The left side counts compatible extensions in the sense used in [the access theory](..). For equal costs and a cover of the cube, $2^{mL}\le |H|N(C,w)$. The label encoder can use unlimited preprocessing. See `Circuit.priced`, `Circuit.survivors_iff`, `Circuit.block_advice` and `Circuit.direct_advice`.

**Numbers.** Consider affine answers over the ternary field after $q$ affine trit probes. Compare three upper bounds on the fraction covered by a single label. The separate estimate lets every block spend the entire overhead $2q$. Counting leaves uses the [sharp affine bound](../parity) of $2^{-m}$ per leaf, capped at one for the tree. The final column rounds the joint estimate alone to a necessary number of advice bits.

| Blocks of 255 | Probes | Separate | Counting leaves | Joint | Bits |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 8 | 0.011687 | $1.53\cdot10^{-6}$ | $2.39\cdot10^{-6}$ | 19 |
| 32 | 16 | 0.58684 | 0.010023 | $5.33\cdot10^{-5}$ | 15 |
| 32 | 32 | 0.99949 | 1 | 0.002482 | 9 |
| 64 | 64 | 1 | 1 | $2.54\cdot10^{-5}$ | 16 |

At eight probes counting leaves wins. At 16 probes the joint bound is over 180 times smaller than either comparison. At 64 probes for 64 blocks it still rules out every cover with 15 advice bits.

## 3. Exact costs without advice

On the entire cube all monomials survive. Take $U$ to contain every bit. Thus $C\ge\sum_b(L-w_b)_+$. For signed parity with every $w_b\ge1$, equality holds. Each block that needs compression successively multiplies two signs at a time, storing the result as a two-valued reading at cost one. Stop when the remaining signs and partial product fit the terminal degree. This includes empty blocks and terminal degrees above the block length. See `Circuit.optimum`.

For a sharper model, allow only adaptive affine trit queries and degree-$r$ terminal answers on the raw bits. If $L=2j+r$ then exactly $mj$ queries are necessary and sufficient, even when $r=0$. The lower bound follows from $2q\ge m(L-r)$. Pair $2j$ signs in each block. Each pair's sum determines its product, leaving $r$ signs to multiply. See `Circuit.depth`. The available computation at a leaf is crucial. The next case has $L=2,r=1$.

## 4. Fixed sketches cost a full trit per pair

Let $a_i$ be the column of a fixed ternary sketch corresponding to bit $i$. The sketch of the set $x$ of true bits is $\sum_{i\in x}a_i$. A constant offset can be removed. After observing the sketch, choose an arbitrary affine form in **all** the bits for each requested answer. Even the output field can vary from the sketch field in the lower bound. On every pair require a two-bit table $f$ for which

$$
f(0,0)+f(1,1)\ne f(0,1)+f(1,0).
$$

**Theorem.** For a perfect matching of $2m$ bits, the column span has dimension at least $m$. For signed parity this is sharp. The ternary sum of the bits in each pair determines the answer.

**A matching lemma over any field.** With rank below $m$, two disjoint linear dependencies hit opposite ends of some matched pair. Here a dependency hits a coordinate when its coefficient there is nonzero.

1. Write $r(A)$ for column rank. Call $A$ overloaded when $|A|>2r(A)$. Take an inclusion-minimal overloaded union of pairs $S$. No element is a coloop in $S$. If deleting it reduced rank, deleting its whole pair would leave a smaller overloaded union.
2. Inside $S$ take an inclusion-minimal overloaded set $C$ without a pairing condition. Its size must equal $2r(C)+1$ by deleting one element. Thus some pair $i,j$ has $i\in C$ and $j\in S\setminus C$.
3. By the two-copy matroid partition theorem, $C\setminus\{i\}$ splits into two bases $A,B$ of the span of $C$. Every subset satisfies the required rank inequality, and the total size is $2r(C)$.
4. Express $a_i$ using $A$. Express $a_j$ using $S\setminus\{j\}$, then rewrite every column from $C$ using $B$. The dependencies so obtained are disjoint.

The proof of step 3 is included in Lean. In fact for integer-valued nonnegative submodular $f,g$ on a finite ground set $S$, the inequalities $|T|+b\le f(T)+g(T)$ for every $T\subseteq S$ imply a partition $S=A\sqcup B$ with $|S|+b\le f(A)+g(B)$. Assign index $i$ to the first side by replacing $f(T)$ by $f(T\cup\{i\})$ on the remainder and raising $b$ by one. Alternatively assign it to the second side. If both assignments fail, taking the two failing sets $T,U$ gives

$$
f(T\cup\{i\})+g(T)\le |T|+b,\qquad
f(U)+g(U\cup\{i\})\le |U|+b.
$$

Submodularity bounds their sum below by the totals for $T\cap U$ and $T\cup U\cup\{i\}$, which require at least one unit more. Induct. This uses integrality at the point of failure.

**Return to the ternary field.** A dependency expresses equality of two subset sums by splitting the coefficients $+1,-1$. Toggle between those two subsets. For two disjoint dependencies the toggles act independently. The four combinations have the same sketch. Every affine form has zero rectangle difference on these four words because the toggles act on disjoint positions. The requested table on the matched pair has nonzero difference. Thus it cannot be computed on this transcript. This proves the theorem. See `PairRead.partition_score`, `PairRead.matched`, `PairRead.matching_bound`, `PairRead.fixed_cost` and `PairRead.fixed_attained`.

## 5. Adaptive probes can do better

Take three pairs, keeping one sign from each pair for the affine terminal answer. To learn the three other signs $x,y,z$ ask for $x+y+z$ modulo three.

* Zero means all three agree. Ask for $z$.
* Otherwise the sum identifies the majority sign. Ask for $y-z$. Zero places the exceptional sign at $x$. A nonzero difference identifies $y$ and $z$, hence the exception.

Multiply each known sign into the remaining literal of its pair. The two probes are optimal by the bound $2q\ge3$. Repeating this gives $2n$ probes on $3n$ pairs. A fixed sketch needs $3n$. See `PairRead.first_iff` and `PairRead.adaptive`.

**A general message recovery theorem.** Suppose a family of permitted ternary readings is a finite linear space separating the $M$ possible messages. If $M\le3^q$, then $q+2$ adaptive queries suffice to recover the message. This is within two of the counting bound for identification. The same guarantee applies when the readings are affine in a larger input and depend only on the message. They must be available to the reader.

Choose a form uniformly in the space. Any distinct pair of messages collides with probability at most $1/3$. Translating the colliding forms by multiples of a distinguishing form gives three disjoint copies. If the child sizes are $k_0,k_1,k_2$, then the expected sum of squares is at most $M(M+2)/3$. For $M>1$ the zero form does strictly worse, so some form achieves strict improvement over that bound. Every child size $k$ then satisfies

$$
(3k-M)^2<4M,\qquad \sqrt k < (\sqrt M+1)/\sqrt 3.
$$

Induct with the allowance $M\le(\sqrt{3^q}+3/2)^2$. One query reduces $q$ by one while preserving this allowance. At $q=0$ at most six messages remain. One query cuts this to at most three. On two or three messages the strict sum-of-squares bound gives an injective query.

Apply this to the $2^m$ possible choices of one bit per pair, with affine forms on those bits. Reading the other bit at each output gives

$$
\lceil m/2\rceil \le q_{\rm adaptive}(m) \le \lceil m\log_3 2\rceil+2,
\qquad q_{\rm fixed}(m)=m .
$$

See `Adaptive.Resolves.count`, `Adaptive.recover` and `Adaptive.upper`. This yields an asymptotic fixed-to-adaptive ratio of at least $\log_2 3$. The precise adaptive rate is open here. A protocol need not recover the selected bits. The proof does not give a polynomial-size description of a near-optimal adaptive tree.

## Independent tests, sources and limitations

Run `python3 -B verify.py` here. The script checks the joint cost formula by enumerating the maximizing subset on small cubes. It also checks every one-row sketch on four bits and every nonempty subset of the ternary plane for the balanced split. On three pairs, translation and scaling of a nonconstant affine query only permute its children. The 364 projective queries give 66,066 unordered pairs of distinct fixed probes. None works. A single query also fails. With adaptivity, 32 first queries permit a second query and affine terminal answers. The test solves each simultaneous interpolation problem by ternary elimination.

A tempting stronger claim is false. A successful affine leaf on $m$ pairs need not have affine dimension at most $m$. On four pairs in sign coordinates, the following three rows with transcript $(0,0,1)$ give a leaf of eight words and affine dimension five. All four products interpolate affinely on it. The script checks the ranks and enumerates the sign inputs.

```text
1 1 1 2 1 1 0 1
0 1 1 2 0 0 2 2
1 1 0 1 0 2 0 2
```

From `lean/mettapedia` run `lake env python3 -B ../../tools/witness-rigidity/replay.py CircuitAudit PairReadAudit AdaptiveAudit` for the kernel checks. The statements above distinguish the general formal proofs from finite enumeration and numerical comparisons.

The ingredients include [Schnorr's algebraic degree bound as summarized here](https://mathworld.wolfram.com/MultiplicativeComplexity.html), [Smolensky's polynomial method](https://www.cs.toronto.edu/tss/files/papers/Smolensky.pdf), [Edmonds's matroid partition theorem](https://doi.org/10.6028/jres.069B.004) and the collision estimate of [Carter and Wegman](https://doi.org/10.1016/0022-0000(79)90044-8). The contributions developed here are the joint observation bound with local gate alphabets and branching, the shared excess formula with advice, the matching obstruction for affine answers and the explicit adaptive comparison. The recovery lemma uses elementary averaging. We make no priority claim for it.

**Design implication.** Keep the range and dependency information for each shared intermediate value. A two-valued result can have half the degree overhead of a trit. If each later action can depend on previous measurements, a fixed list can be strictly more expensive. A query count by itself does not include choosing the queries, storing the branch policy or evaluating an affine form.
