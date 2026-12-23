# Detecting minimum derivative rank with short walks

Assume a quadratic map $P$ on $m$ ternary letters separates legal and illegal words as in the [classification theorem](../rank). The question is whether its derivative has rank $m$ at **every** sign centre. The following test also finds the individual [quiet sites](../detach) when other sites have higher rank.

Write $t_i=a_i+b_i$ and $y_i=a_i$. A sign centre $c$ has all $t_i\ne0$. At each site let $u_i$ retain only the centre letter there and let $v_i$ increase $y_i$ by one with $t_i$ fixed. Flag site $i$ at $c$ if **both** $J_cu_i$ and $J_cv_i$ are nonzero. No rank computation is required. With value access, test whether $P(c+w)\ne P(c-w)$ for $w=u_i,v_i$.

* **Exact test.** Start at any sign centre. A move flips one $t_i$ at fixed $y_i$, or adds one to one $y_i$ at fixed $t_i$. Test all centres reached in at most two moves. The unflagged sites are precisely the quiet ones. There are no flags anywhere in this test if and only if $P$ has minimum rank at all sign centres.
* **Random test.** For each nonquiet site at least a quarter of sign centres flag that site. If minimum rank fails somewhere, a uniform centre detects a flag with probability at least $1/4$. The chance of missing all flags in $k$ independent samples is at most $(3/4)^k$. Missing any particular nonquiet site has the same bound, so the union bound gives $m(3/4)^k$ for missing at least one.
* **Scope.** The test requires the separation promise. It checks a global property. A flag can witness failure of that property without identifying a centre of excess rank. At an individual minimum-rank centre two active sites could be paired.

See [the Lean statements](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalProbeTest.lean). The probabilistic conclusions follow by independent sampling from the proved counting inequality.

Distinct moves commute. Two flips of the same sign cancel, while two additions to a trit give one more point. Thus the exact list has
$$
1+2m+\binom{2m}{2}+m=2m^2+2m+1
$$
centres. For $m=12$ this gives 313 instead of $6^{12}=2176782336$. The count concerns centres. At each one, the test examines two directions per site.

## A general finite difference argument

Let a family of injective moves preserve a finite set and generate a connected graph on it. Give move $j$ a scalar weight $w_j(x)$ that never vanishes there. Degree zero means constant on the sample. A function has degree at most $d+1$ if for each $j$ one can write
$$
p(jx)-p(x)=w_j(x)g_j(x)
$$
with $g_j$ of degree at most $d$. A reading is affine here when each $g_j$ is constant. When the weights are themselves affine, multiplying by an affine reading adds at most one to the degree. This follows by expanding the difference of the product. See [the definitions](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalProbeDegree.lean) and [the product rule](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalProbeAffine.lean).

**[Cover theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalProbeCover.lean).** For any nonzero function of degree at most $d$, there is a fixed list of at most $2^d$ move sequences of length at most $d$ such that from **every** starting point one sequence ends at a nonzero value.

A nonconstant function changes under some move. Apply induction to its nonzero divided difference. Take the resulting list and also the list with that move appended. At every start the difference can be made nonzero, so one of its two endpoints works. Constants need only the empty sequence. Since every walk is injective, the support has density at least $2^{-d}$. The small list in this proof can depend on the function. Testing all short walks avoids needing to know it.

For ordinary polynomials on Cartesian grids there are sharper degree-sensitive results, including the Alon–Füredi theorem as presented by [Bishnoi, Clark, Potukuchi and Schmitt](https://cage.ugent.be/geometry/Files/421/AlonFuredi.pdf#page=3). Here the proof uses the moves directly. It yields the short walks as well as a support bound.

## How a flag gives a quadratic test

At a flagged site the two derivative columns must be independent. A nontrivial proportionality would give a kernel displacement supported on that single site with both coefficients nonzero. The two reflected endpoints would have opposite verdicts, contradicting separation.

Choose two linear readings of the output witnessing independence. Replace the radial input direction by the fixed direction increasing $t_i$ at fixed $y_i$. The determinant of the observed columns changes by the nonzero factor $t_i$ or its inverse. Each entry in these fixed directions is affine in the centre. Under a sign flip the change in $t_i$ is $t_i$ in characteristic three. Under a vertical step the change in $y_i$ is one. These weights are nonzero and affine. Thus the chosen determinant has degree at most two. It is nonzero at the original flag, and any point where it is nonzero flags the same site.

Apply [the density and short walk results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalProbeDensity.lean) to this determinant. Finally the [minimum-rank classification](../rank) forces quietness at every site. Conversely quietness gives at most one derivative direction per site, hence the rank bound.

## Sharpness

Take two letters $(t,y),(u,z)$ and observe
$$
\big((1+t)(t,y),\ (1+u)(u,z),\ t+u+tu\big).
$$
The first two readings already separate. At a sign centre, both sites flag precisely when $t=u=1$. The last reading adds a radial contribution at the first site when $1+u\ne0$, and at the second when $1+t\ne0$. A vertical column is nonzero only at its own positive sign. Thus exactly nine of 36 centres flag anything. [Lean checks this count](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/LocalProbeSharp.lean).

Run `python3 -B checks.py` for the independent endpoint tests. They check all starts for this example and for the maps obtained by scaling or deleting the last reading. [The audit](../../LocalProbeAudit.lean) lists the Lean results. Run `python3 -B ../kernels/export.py probe` here for the standalone proof with Mathlib imports.
