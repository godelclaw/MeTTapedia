# Which distinctions can we afford to forget?

Suppose a public record has to distinguish some pairs of inputs. A proposed change merges two records. Will a second change still be possible afterwards?

Over a field, take two coordinates and forbid erasing the difference $(1,1)$. Forgetting either coordinate separately works. Each choice leaves **one** maximal completion. Repeating the first change is safe, while doing both loses the required distinction. The counts agree even though the next permissible operations differ.

The [Lean proofs](../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) of the basic theory use the namespace `Mettapedia.Combinatorics.WitnessRigidity.Choice`. [The audit](../ChoiceAudit.lean) lists the results. The model admits arbitrary fields, sets of forbidden differences and feature dimensions. Finiteness enters when we count.

## Guide to the results

[Witnesses at every budget](priced) identifies the minimum number of ordered price levels with the number of parallel peeling rounds. On the Petersen spoke cut the maximum number of indispensable rows grows through 12, 18, 20, 20 and 21.

[Cut ranks of five graphs](cut-spectra) gives exact three-colouring flattenings. One fixed vertex order of Heawood attains the best maximum prefix rank over both the binary field and the rationals. For Petersen the integral calculation finds a larger rank drop in characteristic five.

The [OpenGoat question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) asks whether a quadratic observation separating legal from illegal words on $m$ pairs of trits must give at least $2^m$ legal outputs. The general bound here is **$3^{(2-\sqrt2)m}$**, about $1.90323^m$. At [minimum derivative rank](rank) the count is exactly $2^{m+s}$ in any output dimension, where $s$ counts zero vertical squares. At most $m$ output trits [force $s=0$](minimum). The unrestricted $2^m$ question remains open here.

| Start here for | Result |
|---|---|
| [Completions and observers](#from-completions-to-an-exact-state) | Maximal compatible extensions, translation periods, simultaneous forests, adaptive probes and shared labels |
| [The mathematics of distinctions and construction](construction) | A guide to verification, selection, observation costs and dynamics, with links to the Lean proofs and worked examples. |
| [Choosing after disclosure](disclosure) | Exact cost of early and late constraints, joint deadlines, adaptive reads and a conditional ternary bound |
| [Which distinctions can a strategy use?](contingent) | Exact comparison of repeated sensors by deadline and sharp action costs for overlapping reports |
| [How much does a pairwise observer lose?](graded) | Exact error from discarding higher-order groups and imposing the triangle inequality |
| [How much memory does a winning observer need?](controllers) | Sharp memory for every partition and the complete delay formula for a blind countdown with a cyclic clock |
| [Can we reuse the same strategy?](policies) | Exact history and cost tests, amortized GSLT bisimulation, and the allowance lost by matching identical edges |
| [How much does a consistent answer cost?](reversible) | Coset criterion, classification of optimal selection machines, and exact memory versus Bennett weakness |
| [Can one coupling serve every observer?](couplings) | Sharp size of a conflicting family of binary tests, conditional price certificates and the exact v13 coupling criterion |
| [When one fewer observation reveals nothing](inspections) | Sharp inspection costs, logarithmic witnesses for perfect agreement and parity obstructions in v13 |
| [What does finding a certificate cost?](certificates) | Exact leaf relabeling criterion, two-sided bias bounds and sharp read costs even for unnamed votes |
| [When one safe bit costs the whole verdict](parity) | Complete equality spectrum for parity errors, shortest mask partitions and an exact savings identity |
| [Which positions can be saved together?](adaptive) | When one fixed mask always suffices, and an unbounded adaptive advantage at identical Bennett counts |
| [How many observations reveal the price?](observation) | Distinguishing verdicts and counts, fixed query orders, and the exact jump from ambiguity to identification |
| [Which histories can reveal a hidden difference?](moments) | Exact signed moments of covering traces and a sharp product bound for verification width and the spectrum of witness counts |
| [How much ambiguity survives moment agreement?](approximation) | Exact minimax estimation of every statistic on a finite spectrum, extremal laws and sharp cover tests |
| [Which joint laws can verifiers realize?](inspections-lift) | An exact representation by deletions, total variation on every region and sharp intersection costs for adaptive traces |
| [Which count laws can verifiers realize?](realization) | Complete equivalence with moment agreement, exact maximal differences and minimum costs at equality |
| [Can almost every choice work while selection is expensive?](selection) | Sublinear verification, near-linear guaranteed selection, and a necessary range of success counts within each verdict |
| [How much does a shortlist save?](shortlists) | Exact prices for checking and listing, with one successful read order sufficient on every input |
| [Can standalone tests predict joint decisions?](interleaving) | Sharp implementation bounds, exact lattice models and arbitrary interaction tables on three outcomes |
| [How many public moves can three outcomes hide?](public-depth) | Sharp growth rates for interaction depth with arbitrary finite or binary branching |
| [When one transport plan works for every tree](tree-transport) | Pairwise four-point tests, exact optimizer transfer, and a sharp cost of choosing before a random tree is revealed |
| [Uniform transport witnesses](uniform-transport) | Two observers admit uniform witnesses and sharp additive error 1/m on tests of size m. |
| [Three observations](forest-transport) | A full saving of 2 can coexist with saving below 4/3 on every prescribed small support. |
| [Sharp threshold for pair observations](paired-transport) | Uniform and weighted tests both guarantee exactly the levels below 2(k−1)/k when full saving is attainable. |
| [Precision of empirical populations](layer-transport) | Three readings with two- and three-state cells force a geometric law. Exact sample lengths and truncation prices. |
| [Stability and repetition](atom-transport) | Near-maximal penalties force geometric weights up to small total variation. Logarithmic support suffices while repetition caps give a sharp leading loss on dyadic examples. |
| [Indispensable population pairs](rational-transport) | The least suite testing all common and individual real transport prices consists exactly of laws forced by categorical agreements. A single exponential list bound suffices at fixed observer count. |
| [Cost of committing early](commitment) | When the common cost is the sum, precisely the nontrivial pinned pairs are indispensable. Equal splitting of a unit charge exposes each one with sharp finite-list resolution. |
| [Exact agreement by deletion](agreement-repair) | The sharp constant is witnessed by pinned pairs admitting no positive retention. Two readings give a sharp linear bound. Three can require an exponential factor. |
| [Revising an exact agreement](diagonal-repair) | Keeping all shared mass can be the unique worst maximal choice. A sharp edit budget and deadline govern every exactly agreeing history to the optimum. |
| [Choosing compatible answers along a history](path-repair) | Separate requests cost one less unit of error than a coherent history. Six edits per step attain the sharp peak and deadline with each label off by at most one. |
| [Trading temporary error for simultaneous edits](batch-repair) | An exact formula for every error allowance and replication factor. In the interior one extra error unit divides the smallest batch size by four. |
| [Recovering from an arbitrary legal state](connected-repair) | A successful endpoint path can coexist with exponentially many disconnected components. Exact threshold for recovery from every legal checkpoint under local edits. |
| [One observer at every scale](hierarchical-choice) | Exactly when choice has small countercertificates and which acceptance tests a selector can omit. Matching upper and lower certificates for the least preservation allowance. |
| [When small tests miss a joint failure](random-choice) | In a growing family of random tables, the probability of separate success and joint failure tends to one. Bounds on the fewest pairs that can witness failure. |
| [Which machine fields must a bounded observer inspect?](halt) | A held clock recovers exact Mathlib output witnesses. Certified runs permit a strictly simpler observation at every deadline. |
| [What survives addition](factors) | Exactly which readings survive every compatible sum, via two values or maximal ternary extensions |
| [Minimum derivative rank](rank) | Complete classification in any output dimension, exact legal count and minimum dimension for linear recoding |
| [Cost of testing rank](universal) | Exact counts for fixed values, fixed linear measurements and adaptive derivative queries, plus a linear number of flag tests |
| [Testing the rank condition](probe) | Two moves from one centre suffice for an exact local test, and a random centre detects a failure with sharp probability at least one quarter |
| [Exact deletion](detach) | A site with no simultaneous radial and vertical activity contributes exactly two or four legal values |
| [Equal squares at matched sites](mixed) | At minimum derivative rank every site with nonzero vertical square splits off at a cost of two |
| [Which changes can a reading hide?](resampling) | Exact prediction costs with identical polar forms, resampling bounds and a rank obstruction near the lower exponent |
| [Counting inside polar kernels](kernels) | The unconditional finite-group theorem, measured slices and a witness length bound |
| [All minimum-dimensional separators](minimum) | Exactly the independent single-site marks, up to local shears and an affine output change |
| [All nonzero vertical squares](curved) | Minimum derivative rank and a nonzero square at every site force the complete classification in any output dimension |
| [Common derivative directions](normal) | At minimum derivative rank the vertical squares and specified mixed coefficients belong to every derivative image at sign centres |
| [Distinct nonzero squares](twins) | At minimum derivative rank, pairwise distinct nonzero squares force independence and the exact classification |
| [A test at the origin](anisotropic) | At minimum derivative rank, vanishing of the linear term on vertical directions alone forces the complete classification |
| [Affine along a graph](graphs) | A common quadratic zero subspace with a chosen sum or first entry free at each site gives $2^m$, allowing arbitrary linear coupling |
| [Affine dependence on the first entries](pencil) | At least $2^m$ legal outputs in unrestricted dimension when the letter sums are the parameters |
| [Symmetry at minimum dimension](trace) | At most one output trit per site forces zero linear part, surjectivity and equal fibre counts modulo three |
| [Measurements on quadratic differences](measure) | Linear lower bounds on the number of readings needed to detect zero, allowing mixed witness terms |
| [When labels have enough room](labels) | Exact cost of polynomial interpolation under arbitrary quotas, with a test for extending a prescribed choice |
| [Which two words can be left out?](holes) | Sharp odd-cube sizes for polynomial, Boolean, private and shared tests, with a parity classification |
| [Changing one sign centre](turn) | Sharp bound and disappearance of all mixed terms at minimum rank when mixed vertical terms are absent |
| [The derivative and the decoder](quadratic) | A matching theorem at minimum rank and a degree tradeoff |
| [Both coordinates of an output pair](pairs) | Independent squares invisible to the derivative can strengthen the count |
| [Which three points were merged?](triples) | Two identical fibre histograms with a fourfold difference in test cost after 39 independent repetitions |

On a suitable legal flat the problem reduces to bounding the image of $v\mapsto v+B(v,v)$. The following results concern that more general problem. Some apply to arbitrary observations.

| Method | Scope of the result |
|---|---|
| [Associative multiplication](products) | Sharp count, gap and equality cases |
| [Four ternary dimensions](four) | Sharp count and equality cases by Lean reduction and finite enumeration |
| [Serial observations](flags) and [planes](planes) | Sharp bounds in subspaces and restrictions on ideals in a smallest counterexample |
| [Affine blocks](blocks) and [one distribution for every test](mass) | Sharp bound for chains with two-dimensional and arbitrary square-zero layers |
| [Polynomial tests on independent observations](tensor) | Exact product law under mixed tests |
| [Jacobian minors](minors) and [triangular maps](triangular) | Transfer through layers and computer-assisted sharp results for layers of dimensions three and four |
| [Consecutive fibre sizes](secant) | A simultaneous form of the Dawson–Sankoff inequality and the minor condition for Jacobians of corank at most one |

## From completions to an exact state

Write $V$ for a vector space, $K$ for a subspace we agree to erase, and $D$ for forbidden differences. Safety means $K\cap D=\varnothing$. For a feature map $\phi$ and required distinctions $R$, take

$$
D=\{\phi(x)-\phi(y):R(x,y)\}.
$$

An affine readout $b+L\phi$ satisfies the specification precisely when $\ker L$ is safe. Every safe $K$ is realizable by taking the quotient. Obligatory identifications $E$ generate the mandatory kernel $\operatorname{span}\{\phi(x)-\phi(y):E(x,y)\}$. Testing just that subspace decides whether any such simultaneous readout exists.

Let $E(K)$ be the set of maximal safe subspaces containing $K$. Directed unions preserve safety, so every safe kernel extends even in infinite dimension. Three descriptions agree.

* **Completions.** $E(K+L)=E(K)\cap E(L)$. In any join semilattice with a downward closed test and maximal extensions, $E(K)\subseteq E(L)$ exactly when every future request allowed at $K$ is also allowed at $L$.
* **Canonical representative.** $C(K)=\bigcap E(K)$, taking the empty intersection to be $V$. This is the greatest subspace with the same future tests as $K$. It satisfies $C(C(K)+C(L))=C(K+L)$.
* **Single directions.** Let $B_K=\{v:K+\langle v\rangle\text{ is unsafe}\}$. Then
  $$
  C(K)=\{u:B_K+u=B_K\}.
  $$
  Thus knowing which single requests would fail suffices to tell states apart. To grant several requests simultaneously, test their span.

For the last identity, every unblocked vector lies in some maximal completion of $K$. An element of every completion translates that union to itself. Conversely suppose translation by $u$ preserves the union. For any maximal completion $M$, $x\in M$ and nonzero scalar $a$, the vector $a^{-1}x+u$ lies in some completion. Hence $x+au$ is safe. Maximality forces $u\in M$. This proof incorporates rescalings even for asymmetric $D$.

There is an important limit on caching. $C(K)$ represents the *feasibility* of further merges. Saturating to it can erase more than $K$ did. A client reading the actual public values, or charging for them, may need the original kernel as well.

## Counting the outputs

Let $X$ be the finite population we charge for. Its features may be repeated and the obligations may involve other inputs. Each rooted forest on $X$ asks to erase all child–parent differences. Write $K_T$ for their span. Then

$$
\min_{K\text{ safe}} |\operatorname{im}(\phi\bmod K)|
= |X|-\max_{T:\ K_T\text{ safe}} |\operatorname{edges}(T)|
$$

whenever a safe kernel exists. The Lean statement `forest_iff` uses equivalence of bounds and handles even an infeasible specification. Every tree lies in one fibre. Conversely stars formed inside the fibres realize equality. Linearly dependent edges count separately. It is the number of input records merged that matters here.

**For [the ternary quadratic question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2)** use $\phi(v)=(v,v\otimes v)$. The universal property of the tensor product gives every affine plus bilinear-on-the-diagonal readout. Every resulting finite-dimensional quotient can be sent in field coordinates. The charged vertices are all $7^m$ legal words. Forbid a difference precisely when it joins a legal word to an illegal one, allowing all cross-site terms. By `Ternary.sharp_iff` the proposed $2^m$ bound is equivalent to requiring **at most $7^m-2^m$ edges** in every safe forest. This removes the quantifier over output dimensions. The extremal inequality still needs proof.

## Weights and independent repetitions

For an observer $f$ and probability $p$ on $X$, put $w_p(f)=\Pr[f(U)=f(U')]$ for two independent draws. This is the sum of squared fibre masses. Cauchy gives $1\le |f(X)|w_p(f)$. For nonempty $X$, equality is attained by choosing one representative from each fibre and giving them equal weight. Consequently a lower bound $n$ holds exactly when **for every maximal safe kernel** there **exists** a distribution with $n w_p\le 1$. Finding a small family of distributions with this property is a separate mathematical problem. An arbitrary choice of representatives already needs knowledge of the fibres.

The event of pairs individually possible after $K$ is the union of the equivalence events over $E(K)$. Its mass bounds every further safe observer's collision probability from above. At maximality it is exact. The proof uses the additive probability calculation `probWeakness` from [QuantaleWeakness](../../../lean/mettapedia/Mettapedia/Algebra/QuantaleWeakness.lean). Taking a supremum of pair weights would answer a different question.

For a family of independent obligations a difference is forbidden if **any** of its projections is forbidden, whatever the other entries. Every jointly safe kernel is then contained in the product of its projections, which is itself safe. Maximal kernels are exactly products of maximal kernels. Thus on the full product population the individual lower bounds multiply, even if a single linear readout acts on all coordinates. This hypothesis needs to be checked. For example, with two source symbols, each of two receivers knowing the other's symbol, broadcasting the sum needs only $|F|$ values. With no side information $|F|^2$ are necessary.

Independent probabilities multiply under independent observations. A different theorem, `amplify_pairs`, allows arbitrary correlated weights on each repeated population. If for unboundedly many $k$ one can put a distribution $p_k$ on $X^k$ with

$$
n^k w_{p_k}(f^{\times k})\le C k^d,
$$

then $|f(X)|\ge n$. The exact identity $|f^{\times k}(X^k)|=|f(X)|^k$ absorbs the polynomial loss. This uses the repetition of a fixed observer and makes no assumption that an arbitrary joint quadratic observer is independent.

## Two consequences for systems with shared information

**Linear index coding.** Receiver $i$ knows $S_i v$ and wants $T_i v$, with both maps linear and the source ranging over the whole space. The forbidden changes satisfy $S_i u=0$ and $T_i u\ne0$ for some $i$. A safe kernel admits linear corrections $C_i$ with $T_i=C_i S_i$ on that kernel. Hence every maximal kernel is exactly the kernel of the stacked residual $(T_i-C_i S_i)_i$. Minimizing its rank recovers the full-source linear minrank criterion.

Now let a sender pick each scalar linear probe after seeing the earlier answers and postprocess the transcript arbitrarily. Fix **any** input $v$ and freeze its path. Every perturbation in the common kernel of the probes follows that same path. A forbidden change there would make a receiver see the same message and side information and require a different answer. Thus the frozen probes themselves work for the whole space. In finite dimension, the minimum worst-case number of scalar probes equals minrank. The assumptions exclude restricted source promises, nonlinear probes and receiver-specific adaptive access. The cost here is the number of probes, which may exceed the size of the final public message.

**Public agreement and hidden choices.** For public data $f$ and any joint demand $d$, the minimum alphabet for one unrestricted shared label is the maximum of $|d(f^{-1}(z))|$ over public values $z$ (zero for empty input). The lower bound is an injection within each fibre. The upper bound reuses labels between fibres. For mandatory linear merges take $f$ to be the quotient by their span. A demand can be an entire table of responses to future queries. Counting choices separately for each query loses the requirement that a single label support them all.

This explains one boundary of the [audited public-syntax obstruction](../../../lean/mettapedia/Mettapedia/Computability/PNP/README.md). If public data must be identical and a designated demand differs, no processing of that public value can meet both requirements. Allowing extra labels changes the model and incurs the fibre cost above. Nothing here supplies such a label to the original observer or settles P versus NP.

## Proof map and provenance

| Modules prefixed by `Choice` | Main results |
| --- | --- |
| Completion, Period, Signals | `subset_iff`, `greatest`, `period`, `one_direction`, `compare_count`, `pair_bound` |
| Observer, Forest, Quadratic, Ternary | `admissible`, `forest_iff`, `binary_quadratic`, `Ternary.sharp_iff` |
| Probability, Product, Amplify | `adaptive`, `maximal_pi`, `direct_product`, `prob_product`, `amplify_pairs` |
| Index, Adaptive | `Index.maximal_residual`, `Index.minrank`, `Index.path`, `Index.adaptive_minrank` |
| Public, Control | `feasible`, `public_advice`, `Control.equal_counts`, `Control.coupled`, `Control.separate` |

[Bennett's extension counts](https://arxiv.org/abs/2301.12987) and [Goertzel's quantale-weakness approach](https://arxiv.org/abs/2510.08814) motivate retaining which completions remain compatible and comparing pair events. The repository already treats [independent and coupled completions](../../../lean/mettapedia/Mettapedia/Enactive/CompletionComposition.lean) and [distribution-sensitive comparisons](../../../lean/mettapedia/Mettapedia/Enactive/CredalWeakness.lean). The finite count here instantiates `bennettWeakness`. The intersection law and the period characterization do not require a probability model.

Comparison in every future context is familiar from [syntactic monoids](https://arxiv.org/abs/1504.02694). Translation stabilizers are standard in [additive combinatorics](https://arxiv.org/abs/1303.3539). The [coded side information literature](https://arxiv.org/abs/1506.00785) supplies the minrank setting. Affine path certificates are familiar from [parity decision trees](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.16/LIPIcs.CCC.2025.16.html). The synthesis here identifies the completion intersection with the period of the rejected requests, converts the exact output problem to simultaneous forests, and applies the same kernel test to every adaptive path. No priority claim is intended.

To check the proofs from `lean/mettapedia` with the repository toolchain, run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py ChoiceAudit
```
