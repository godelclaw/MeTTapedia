# Quadratic images and associative multiplication

Let $V$ have dimension $m$ over a finite field of odd order $q$. Let $B$ be a commutative bilinear product on $V$. Write $xy=B(x,y)$ and $f(x)=x+x^2$. No multiplicative identity is assumed.

**If the multiplication operators commute, then**

$$
|\operatorname{im} f|\ \ge\ \left(\frac{q+1}{2}\right)^m.
$$

This is sharp for every $m$, by componentwise multiplication. For a commutative product, $x(yz)=y(xz)$ is equivalent to associativity. The identity can be checked on triples of basis vectors.

**Over the ternary field**, under the same hypothesis, either

* $|\operatorname{im} f|=2^m$, with the algebra a product of copies of $\mathbb F_3$ and $\mathbb F_3[\epsilon]/(\epsilon^2)$, or
* $|\operatorname{im} f|\ge (5/4)2^m$.

Every product in the first case attains equality. The empty product includes dimension zero. The gap factor is best possible. In $\mathbb F_3\oplus U$ with $\dim U=2$ and $U^2=0$, the map $(a,u)\mapsto (a+a^2,(1+2a)u)$ takes nine values with first coordinate zero and one with first coordinate two.

## How to apply this to a separating quadratic

Take a sign centre $c$ and the legal flat $c+E(U)$ from the [polar kernel argument](../kernels) for the [ternary separation question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2). Its dimension is at least $m-s$ for $s$ linear measurements. Write the encoder as $P(x)=d+Lx+Q(x,x)$ with any bilinear $Q$, and $J$ for its derivative at $c$.

The restriction $JE$ is injective, so pick a linear left inverse $R$. Define

$$
xy=-R\left(Q(Ex,Ey)+Q(Ey,Ex)\right).
$$

Then $R(P(c+Ex)-P(c))=x+x^2$ since $-2=1$ in the ternary field. If the multiplication operators commute for **one** choice of $E,R$, the legal image on the slice has at least $2^{m-s}$ values. Fewer than $(5/4)2^{\dim U}$ legal values would force this projected product to have exactly the specified factors. Extra output coordinates could distinguish inputs merged by the projection.

For $s=0$ this reaches the target $2^m$ under the stated test. A smaller example would give a flat on which **every** left inverse has a nonzero commutator. We do not know whether an appropriate commuting choice always exists. The test only uses the values on the flat after it has been selected.

## Proof

An idempotent $e$ splits $V$ into the fixed space and the kernel of multiplication by $e$. Every $x$ is $ex+(x-ex)$. Both spaces are closed under products, and their mixed products are zero by associativity. The input sizes multiply, as do the image sizes. Split whenever both spaces are nonzero. We are left with factors where every nonzero idempotent is an identity.

Here is the finite semigroup fact used twice below. A nonempty finite set closed under multiplication contains an idempotent. Pass to a minimal nonempty closed subset $T$ and take $a\in T$. The set $aT$ is closed, so $aT=T$. The nonempty closed set of $b\in T$ with $ab=a$ is then also $T$, giving $a^2=a$.

In an unsplit factor, if $f(x)=f(y)$ for $x\ne y$, multiplication by $-(x+y)$ fixes $x-y$. Apply the semigroup fact to the multipliers fixing this nonzero vector. The resulting idempotent is an identity $e$. Without such a collision the map is injective and we are done.

Call an element singular if its multiplication operator has a nonzero kernel. Singular elements are closed under subtraction. Otherwise for singular $a,b$ with invertible difference multiplier, solve $(a-b)d=a$. Multiplication by $d$ fixes the kernel of $b$ and kills the kernel of $a$. The elements having these two effects form a nonempty closed set. An idempotent in it can be neither zero nor an identity, which contradicts the choice of factor.

In a factor of order $D=q^r$ with identity, the $q$ translates of the singular elements by scalar multiples of $e$ are disjoint. Thus at least $D-D/q$ elements are nonsingular. Their squares have at most two roots each. Indeed, $x^2=y^2$ with $y\ne\pm x$ makes both $x-y$ and $-(x+y)$ singular, hence $2x$ singular. A nonsingular element cannot square to zero.

Completing the square via $(e+2x)^2=e+4f(x)$ gives at least $1+(q-1)D/(2q)$ values. This is at least $((q+1)/2)^r$. For $r=1$ it is exact. For $r\ge1$ the difference between the next bound and $(q+1)/2$ times the present one is

$$
\frac{q-1}{4}\big((q-1)q^{r-1}-2\big)\ \ge\ 0.
$$

For $q=3$ and $r\ge3$, the count is at least $1+3^{r-1}\ge(5/4)2^r$, starting at ten for $r=3$. In dimensions one and two any strict increase above $2^r$ gives the same gap by integrality. The gap persists under products.

At ternary equality, a nonzero unsplit factor must have an identity. In dimension one this gives the field. In dimension two we must have a nonzero singular element $v$, since otherwise the eight nonsingular elements yield at least five squares including zero. The vectors $e,v$ form a basis. Write $v^2=ae+bv$. Multiplying by a nonzero vector killed by $v$ gives $a=0$. Now $v-be$ is singular, as it kills $v$. Subtract it from $v$ to obtain $b=0$. This gives the dual numbers. Conversely on the dual numbers $f(a+b\epsilon)=a+a^2+(1+2a)b\epsilon$ takes exactly four values.

## A control and a finite classification

The normalized map

$$
(x,y,z)\ \mapsto\ (x+xy-xz,\ y+xy-yz,\ z+z^2)
$$

has nine values over $\mathbb F_3$. Its multiplication operators fail to commute. This shows why the gap theorem needs a hypothesis. The example is a quadratic map on a flat. It makes no claim about extension to a separating map.

The [enumeration](../kernels/three.cpp) runs over all $3^{18}$ normalized ternary quadratic maps in three variables. It checks commutation via the equivalent associativity identity for every map with eight values. All 7,488 pass. Independently, [checks.py](checks.py) changes basis in the two products allowed at dimension three. Among 11,232 invertible basis changes, the two distinct orbits have 1,872 and 5,616 multiplication tables. Their sum is exactly 7,488. Thus in dimension three these two orbits exhaust the minimizers even if associativity is not assumed. The finite computations are separate from the Lean proofs.

## Provenance and replay

The algebra uses the usual decomposition by idempotents. For the unital background see [the Stacks Project on Artinian rings](https://stacks.math.columbia.edu/tag/00J4) and [Liu and Zhou on squares of units in finite rings](https://arxiv.org/abs/1504.02934). The argument here starts with the normalized quadratic map, includes factors without identity and gives a ternary gap and equality test on measured flats. The legal directions are from OpenGoat contributions `409cac8ba66d` and `1ea5e5e194d3`. No priority claim is intended.

The [Lean audit](../../PeirceAudit.lean) names the results in `Mettapedia.Combinatorics.WitnessRigidity.Peirce`.

| Result | Lean theorem |
|---|---|
| Idempotent preserving a fixed and a null vector | `Laws.preserve` |
| Unsplit factors | `Laws.singular_sub`, `Laws.local_count`, `Laws.unsplit` |
| Multiplication of counts | `Split.image` |
| General image theorem | `Laws.image`, `Laws.full` |
| Ternary gap and equality | `Laws.gap`, `Laws.equality` |
| Affine restriction and obstruction | `commute`, `sharp`, `failure` |

From `lean/mettapedia` run the isolated replay

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py PeirceAudit
```

From this directory the finite tests and the standalone Mathlib export use

```sh
python3 -B checks.py
g++ -std=c++17 -Wall -Wextra -pedantic -O3 ../kernels/three.cpp -o three
./three
python3 -B ../kernels/export.py products > Products.lean
```

The export also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
