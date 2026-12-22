# Quadratic images in four ternary dimensions

For **every** homogeneous quadratic map $Q:\mathbb F_3^4\to\mathbb F_3^4$, the map $f(x)=x+Q(x)$ takes at least 16 values. At equality the commutative product recovered by polarization is associative. The [classification](../products) then leaves just three algebras up to change of basis.

This is a computer-assisted result. The active direction reduction is [proved in Lean](../../AxisAudit.lean). The finite case check is a [C++ enumeration](four.cpp) outside the Lean kernel.

**Application.** In the [separating quadratic problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), the [flat selection](../kernels) and a linear left inverse for its derivative give a projected map of this form. A four-dimensional legal flat therefore gives at least 16 legal outputs regardless of the dimension of the original output. In particular this gives the sharp bound at four sites. It leaves the general problem open.

## Why a low rank direction exists

Over a finite field of odd order $q$, write $xy$ for a symmetric bilinear product, with $Q(x)=xx$. Let $M_d x=dx$, $D=|V|$, $N=|f(V)|$, and let $C$ count ordered pairs with equal outputs. Then

$$
D^2\le NC,\qquad
C=\sum_{d\in V:\ d\in\operatorname{im} M_d}q^{\dim\ker M_d}.
$$

Indeed $x-y=d$ and $z=-(x+y)$ give invertible coordinates on the pairs, and equality of outputs is exactly $M_d z=d$. Each soluble equation has one coset of the kernel as its solution set. This makes the collision estimate of [the group proof](../kernels) exact before Cauchy–Schwarz. This step uses no associativity.

Here $D=81$. If every active nonzero $d$ had rank at least three, $C$ would be at most $81+80\cdot3=321$. But $16\cdot321<81^2$. Thus whenever $N\le16$, some nonzero $d$ lies in its own multiplier image and has rank one or two. The Lean results are `Axis.exact_count`, `Axis.rank_test` and `Axis.four`.

## Why 90 profiles suffice

Change the input and output basis together. Use $d$ as the first vector and $e$ as the second. In rank two choose $e$ to complete a basis of the multiplier image. Encode the four basis vectors by integers $1,3,9,27$ in base three, with the first coordinate in the units place. Fix the first two columns $a=M_d d$ and $b=M_d e$. All columns are supported on the first two coordinates. In rank one they lie on the first coordinate alone.

For each choice of $a,b$ write $U=\langle d,e\rangle$ and $H=M_d(U)$. The map $V/U\to\operatorname{im}M_d/H$ is onto. Choose a basis downstairs adapted to it, then adjust the lifts by vectors in $U$ to realize any representatives of the prescribed cosets. This leaves $d,e$ unchanged. It gives the following last two columns, with the weights counting all possible ordered column pairs they represent.

| Rank | $\dim H$ | Last two columns | Weight |
|---|---|---|---:|
| 2 | 2 | $0,0$ | 81 |
| 2 | 1 | $w,0$ for a fixed $w\in U\setminus H$ | 72 |
| 2 | 0 | $d,e$ | 48 |
| 1 | 1 | $0,0$ | 9 |
| 1 | 0 | $d,0$ | 8 |

In the second row there are $81-9$ pairs extending the given line. In the third row there are $8\cdot6$ ordered bases. Each change of basis acts bijectively on the completions of the fixed columns. The exhaustive test uses $9^2+3^2=90$ profiles. The weights serve only as an independent count check.

## How the remaining search works

The other basis vectors $i,j,k$ after $d$ span a complement. A free completion is specified by the six values of $Q$ at

$$
i,\quad j,\quad i+j,\quad k,\quad k+i,\quad k+j.
$$

These determine the diagonal and mixed coefficients since $xy=Q(x)+Q(y)-Q(x+y)$ in characteristic three. For every line in this complement choose one representative $v$. Once $Q(v)$ is determined, add to a set of outputs all six values

$$
Q(v)\pm v+t d+t^2 M_d d\pm 2t M_d v,\qquad t\in\mathbb F_3,
$$

using matching signs. The line through $d$ itself contributes three inputs. Together that is $3+13\cdot6=81$. The thirteen representatives are the three basis vectors, the six pairwise sums and differences, and the four $k\pm i\pm j$. The program stops extending a partial table as soon as the already determined outputs exceed 16. Nothing can remove them.

The search leaves **82,251** completions across the profiles. All have 16 values. All commute on each triple of basis vectors. Trilinearity extends this to all vectors.

## A second count

Let $F=\mathbb F_3$, $A=F[\epsilon]/(\epsilon^2)$ and $g=|\mathrm{GL}_4(F)|=80\cdot78\cdot72\cdot54$. The three products below give $10,108,800$ distinct multiplication tables in total. The denominators account for permutations of identical factors and the two rescalings of each square-zero generator. The primitive idempotents must be permuted by every automorphism, and a field factor cannot be exchanged with a dual-number factor.

| Product | Tables | Rank-one directions per table | Rank-two directions per table |
|---|---:|---:|---:|
| $F^4$ | $g/24$ | 8 | 24 |
| $F^2\times A$ | $g/4$ | 6 | 18 |
| $A^2$ | $g/8$ | 4 | 16 |

All directions are active in these unital products. The rank generating polynomials per factor are $1+2z$ and $1+2z+6z^2$. Multiply them to obtain the two right columns. Weight the program counts by the column multiplicities above, then by 80 choices for $d$ and, in rank two, 13 planes through its line. This gives **56,609,280** marked rank-one tables and **181,958,400** marked rank-two tables, exactly the two sums predicted by the table. The program checks both.

## Reproduction

From this directory run

```sh
g++ -std=c++17 -Wall -Wextra -pedantic -O3 four.cpp -o four
./four
```

From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py AxisAudit
```
