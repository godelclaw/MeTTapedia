# The largest sound ternary quadratic system

Consider $m$ ordered pairs $(a_i,b_i)$ over the field of three elements. The forbidden pairs are $(1,2)$ and $(2,1)$. Write $x=a+b$, $y=a$, so a legal input satisfies $x_i=0\Rightarrow y_i=0$ at every site.

**The maximum size of a common zero set contained in the legal inputs is $6^m$.** The only maximizing set consists of inputs with every $a_i+b_i\ne0$. It is defined by the equations $(a_i+b_i)^2=1$. The upper bound allows arbitrarily many equations, arbitrary interactions between sites, and constant second differences in place of a polynomial presentation.

This sharpens [OpenGoat 895831a18358](https://opengoat.com/c/pnp/t/895831a18358cec62ab14deb8b744ca4856071a77c85b7fadd080f11001fedc1). The accepted biased three-switch argument established an exponential gap below seven. Its checked mixture gives a base of about 6.99517. The six-point example in one coordinate was already recorded on the [projection thread](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58). The bounds here also apply to systems with auxiliary variables.

## A signed count with a square-sum bound

Give a legal pair weight $2$ and a forbidden pair weight $-1$. Write $W(p)=\prod_i w(p_i)$. For any vector of quadratics $P$ let

$$
h(z)=\sum_{P(p)=z}W(p).
$$

The main inequality is $\sum_z h(z)^2\le144^m$. One can think of the squares as counting two inputs giving the same output, with signs. An entire fiber of legal inputs contributes its usual cardinality times $2^m$ to $h$. Thus one such fiber has size at most $12^m/2^m$.

Here is why the inequality holds. Let $\omega$ be a primitive cube root of unity. By character orthogonality the left hand side equals

$$
\mathop{\mathbb E}_{f}\sum_{p,r} W(p)W(r)\,\omega^{f(P(p)-P(r))}
$$

where $f$ ranges over all linear forms on the output space. Write $p=u+d$ and $r=u-d$, a bijective change of variables. For fixed $f,d$ the exponent is affine in $u$, even if the original system coupled every site. Write it as $c+\sum_i \ell_i(u_i)$. Summing over $u$ now gives $\omega^c$ times a product of the following nine-point sums.

$$
T(d,\ell)=\sum_{u\in\mathbb F_3^2} w(u+d) w(u-d)\,\omega^{\ell(u)} .
$$

These numbers are integers since $u$ and $-u$ have the same weight. The local maxima of $|T|$ are small enough to add exactly.

| Difference $d$ | Number | Maximum over $\ell$ | Maximum at nonzero $\ell$ |
|---|---:|---:|---:|
| Zero | 1 | 30 | 6 |
| First coordinate zero, second nonzero | 2 | 21 | 15 |
| First coordinate nonzero | 6 | 12 | 12 |

Consequently the sum over all $d$ is at most $(30+2\cdot21+6\cdot12)^m=144^m$. The negative weight matters. With zero on the two forbidden pairs the trivial character already gives $14^{2m}$, with no gap.

At equality every term must attain its upper bound in real part. For differences $d$ with $d_x=0$ at every site, all local slopes must therefore be zero. The constant phase must also be one. This holds for every $f$, so $P(u+d)=P(u-d)$ for all such $d,u$. The map is independent of $y$. A sound fiber then excludes every $x$ with a zero coordinate, since varying that $y$ freely would admit a forbidden pair. Cardinality forces the full maximizing set.

## Reusing a system for several outputs

Suppose $P$ separates legal inputs from all others. Write $A$ for its set of outputs on legal inputs. Then

$$
14^{2m}=\left(\sum_{z\in A}h(z)\right)^2\le |A|\,144^m,
\qquad 49^m\le |A|\,36^m.
$$

This proves an exponential bound in the setting of [504d4db14d4f](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2). The requested $2^m$ is stronger. See also the [exact three-site result](../colors).

More generally, let $G$ index different maps $P_g$. Allow arbitrary integer scores $C_g$ on their output spaces with aggregate $\sum_g C_g(P_g(p))$ zero off the legal set and at least $D\ge0$ on it. This includes rational scores after clearing denominators and permits cancellation on illegal inputs. Cauchy–Schwarz on the pairs $(g,z)$ gives

$$
D^2\,14^{2m}\le |G|\,144^m\sum_{g,z} C_g(z)^2.
$$

For a cover by accepted output lists this lower-bounds the product of the number of systems and the total list length, even with arbitrary overlap.

Take a quadratic system with $k$ auxiliary trits. Group the $3^k$ possible witnesses by the linear map on inputs contributed by their mixed terms. There are $3^r$ groups, where $r$ is the rank of the map from the witness space to the space of these linear maps. Within each group, only the required output value changes. The bounds become

$$
49^m\le 36^m\,3^{k+r},\qquad 7^m\le6^m\,3^k.
$$

The first inequality holds after **every** change $z\mapsto z+Lp$ with $L$ linear. Taking the smallest such rank avoids charging an interaction introduced by a coordinate convention. The second follows from $r\le k$. These inequalities alone allow $k=m/2$.

## Proofs and checks

The transformation is ordinary quadratic differencing and character orthogonality. Related quadratic-phase overlaps occur in [work on stabilizer fidelity](https://eprints.whiterose.ac.uk/id/eprint/150621/1/q-2019-09-02-181.pdf). We use no theorem about multiplicativity of such overlaps. The signed measure, its tight local estimates, the equality argument and the grouped witness application are the contributions of this calculation. No priority claim is intended.

The [Lean modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use only integers for the character calculation, replacing each phase by twice its real part. The namespace is `Mettapedia.Combinatorics.WitnessRigidity.Energy`.

| Result | Module and theorem |
|---|---|
| Local 81 entries and character action | `EnergySite.table` |
| General tensor bound | `EnergyBound.bound` |
| Common zero set, including equality, in original coordinates | `EnergyPairs.zeros` |
| Example attaining the bound | `EnergySix.thick_card`, `EnergyExtreme.axes_quadratic`, `EnergyExtreme.axes_valid` |
| Image of an affine plus bilinear presentation | `EnergyPairs.image_floor` |
| Signed scores and arbitrary covers | `EnergyCombination.combination`, `EnergyGroups.partitioned` |
| Rank after a witness change | `EnergyShear.witness`, `EnergyShear.unconditional` |

The filenames precede the theorem names in this table. Run `lake env python3 -B ../../tools/witness-rigidity/replay.py EnergyAudit` from `lean/mettapedia` for fresh compilation, axiom checks and kernel replay.

Run the independent finite checks here with

```sh
python3 -B local.py
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic two.cpp -o two
./two
```

The Python check refines partitions by all scalar quadratics, so it includes every vector system at one site. It finds 1,242 partitions and one six-point sound set. The C++ check scans all 4,782,969 scalar quadratics on two pairs modulo constants. Exactly nine attain the energy bound, all linear combinations of the two squared first coordinates. The second energy level is 17,280 and is attained by 36 forms. These two-site counts are computational checks.
