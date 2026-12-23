# Can one coupling serve every observer?

Take a uniform sample from $00,11$ on the left and a uniform sample from $01,10$ on the right. Either bit can agree perfectly under a suitable pairing. Every paired sample disagrees on **exactly one** bit. A demand for simultaneous agreement is stronger than two separate demands.

How many observations do we need to inspect to locate a conflict? Allow each observation to constrain a conditional probability, and require one coupling of the two laws to serve them all.

**With $m,n$ positive atoms, the answer in the worst case is $(m-1)(n-1)+1$.** A failure has a finite weighted certificate. The upper bound applies to infinite families. For $m,n\ge 2$ the bound is sharp even if every test just compares one bit from each side and all tests use the same unconditional error budget.

For four atoms on each side, ten tests suffice and may be necessary. In the example below every nine can meet the common budget $8/27$. The exact optimum with all ten is $3/10$.

## Application to Goertzel's v13 coupling

The [formal specification](../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13FaithfulM4Spec.lean) asks for one coupling per parameter, scale and target coordinate. Fix a nonnegative leakage bound $B$ as a function of the parameter and scales. At each coordinate the two marginals are the actual world law conditioned on the target bit being false and true, respectively.

The [catalogue](../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointCatalogue.lean) includes all of the following comparisons.

* A declared neutral public primitive must have zero probability of disagreement on each relation confined to equal public inputs.
* For every legal pair of prefixes and common safe probe, the probability of unequal readings conditional on that prefix pair must be at most $\exp B-1$ whenever the condition has positive mass.
* For every eligible unsupported gauge assignment on $J$, each endpoint must give the assignment conditional probability $2^{-|J|}$. Each equality contributes two one-sided tests. The prefix restrictions are those in the formal record.
* A separate switch adds Definition 7.4, which requires agreement on **every** positive-mass pair for each neutral public primitive.

[Reconstruction](../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointEquivalent.lean) proves equivalence in both directions. Set `coherent := False` for D.48 alone and `coherent := True` to add Definition 7.4. The geometry and local component data are parameters. There is no assumption of a complete M4 construction.

[The certificate theorem](../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13JointCertificate.lean) gives an alternative to constructing all the couplings. Failure at the fixed bound is equivalent to finding a parameter, scales and a target coordinate with one of two obstructions.

1. One conditioning phase has zero probability.
2. With both phases defined, a finite weighted list of at most $(m-1)(n-1)+1$ comparisons and two price lists passes the strict test below. Here $m,n$ count the **positive-mass worlds in the two phases**.

Conversely, if every small subfamily at each coordinate admits a coupling with the required marginals, the entire record at that bound exists. Different subfamilies may use different couplings. The empty subfamily still requires the correct marginals.

This localizes failures in proposed revisions. The [existing no-go theorem](../../../../lean/mettapedia/Mettapedia/Computability/PNP/PNPv13NeutralSyntaxCouplingObstruction.lean) still rules out the full combination of public observability, neutrality, rigidity and support-wide coherence. The size bound concerns a number of inequalities. It gives no polynomial bound in the public instance size, no complexity bound for the real coefficients and no algorithm for selecting couplings uniformly over scales. The sharp example concerns the general law. Realizing it inside the other manuscript requirements would need additional work.

## How to verify a certificate

Write $p,q$ for the two laws on their positive supports. For an upper bound $b$ on $\Pr(E\mid C)$ use the loss

$$
f(x,y)=1_{E\cap C}(x,y)-b\,1_C(x,y).
$$

A lower bound uses the negative of that loss. A test passes if its expected loss is nonpositive. This treats a condition of probability zero exactly as the guarded specification does.

For the selected tests form $g=\sum_i w_i f_i$ with $w_i\ge 0$. The two signed price lists $u,v$ must satisfy

$$
u(x)+v(y)-\mathbb E_p u-\mathbb E_q v < g(x,y)
\qquad\text{for every supported pair }(x,y).
$$

The left side has mean zero under any coupling. A passing coupling would give the right side nonpositive mean. The strict comparison is therefore a certificate checked using only the two marginal laws and the displayed data.

Completeness follows by separating a convex cone of finite combinations and centered prices from the open positive orthant. The separating functional yields a probability law. Both signs of each coordinate price are available, forcing the marginals. Deleting any one row and column leaves $(m-1)(n-1)$ free entries and preserves all distinctions between plans with the same marginals. Helly's theorem in those coordinates bounds the number of tests in a certificate.

## Why one-bit tests attain the bound

Put $a=m-1$, $b=n-1$, $d=ab$. On each side give a special atom mass $1/2$ and spread the rest uniformly over the ordinary atoms. Set $R=1/(2a)+1/(2b)$.

* For each ordinary pair $(i,j)$, compare the indicators $[x=i]$ and $[y=j]$. The mismatch probability is $R-2\pi_{ij}$.
* For the extra test compare $[x=\star]$ with $[y\ne\star]$. Its mismatch probability is $2\pi_{\star\star}$.

The corner mass equals the sum over the ordinary rectangle. Hence the sum of all $d+1$ mismatch probabilities is **always** $dR$. Filling the ordinary rectangle with constant entries $R/(2(d+1))$ makes every test cost $dR/(d+1)$, attaining the average lower bound.

After dropping one test, raise each ordinary entry to $R/(2d)$, except that a dropped ordinary pair receives zero. Every retained test then costs exactly $(d-1)R/d$. The row and column remainders are nonnegative since $R\le1$. This gives the strict gap $R/(d(d+1))$.

## Provenance and checks

The separation argument is finite convex duality. Compare [Zaev on transport with additional linear constraints](https://arxiv.org/abs/1404.4962). The dimension argument uses the classical [transportation polytope](https://www.ub.edu/comb/vincentpilaud/documents/publications/HahnleKleePilaud_DecomposabilityTransportationPolytopes_PAMS.pdf) and [Helly's theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Radon.html). The explicit sharp family with one shared tolerance and the reconstruction of both versions of the v13 record are the points of the application. No historical priority claim is intended.

The core is in the `JointTest` modules under [WitnessRigidity](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). The main declarations are `small_certificate`, `impossible_iff`, `assemble` and `Half.sharp`. The bridge exports `V13Joint.record_iff`, `V13Joint.record_of_tests` and `V13Joint.failure_iff`.

From the Lean project directory, after building the bridge and core targets, run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py JointTestAudit
lake env lean ../../tools/witness-rigidity/compatible/couplings/Bridge.lean
python3 -B ../../tools/witness-rigidity/compatible/couplings/checks.py
```

The independent rational checks evaluate raw bit comparisons on 882 plans over 49 shapes. On two-by-two tables they compare the guarded probability with its linear form in 28,512 null and 86,688 positive cases, and verify 298 price certificates for pairs of incompatible conditional cuts.
