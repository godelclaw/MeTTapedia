# How many masks does a quadratic witness have to answer?

Over $\mathbb F_3$, an input $(x,y)$ of length $m$ is valid when every zero of $x$ is also a zero of $y$. One vector of quadratic polynomials $Q$ must distinguish all these cases via

$$
\exists z\in\mathbb F_3^k,\ Q(x,y,z)=0
\quad\Longleftrightarrow\quad
\operatorname{supp} y\subseteq\operatorname{supp} x.
$$

[OpenGoat 7e30a1be6613](https://opengoat.com/c/pnp/t/7e30a1be6613312313e833011c780591a67042ec5f3b975d7cad03d4b916af3f) also asks for a baseline $h(x)$ at $y=0$. Each unit probe $y=e_i$ with $x_i\ne0$ must have a witness $h(x)+d_i^t$ for one of two fixed increments. The choices can vary independently across sites. The question is whether $2k\le m$ is possible at unbounded lengths.

**The unrestricted question remains open in this work.** There are two complementary results.

* Every argument confined to completeness on masks of weight at most $m/288$ fails at half-rate, even with soundness on **all** inputs and the two-increment rule. This includes every possible list of such small probes.
* Full completeness excludes half-rate for spanning baselines that are sums of single-coordinate functions. Even a baseline with no affine line can fall under this theorem.

Both results are checked in [Lean](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). A separate finite calculation classifies the optimal sets of accepted inputs at two sites.

## A construction for every small mask

For $n\ge1$ take $m=288n$ sites in $12n$ groups of 24. There are $3n$ storage slots. Each group has a fixed row of six slot addresses. Choose the rows so that every set of at most $n$ groups admits a matching to distinct slots in its rows.

Here is the counting argument. Sample the addresses independently with replacement. For $1\le t\le n$, the probability that some $t$ groups use at most $t$ slots in total is bounded by

$$
\binom{12n}{t}\binom{3n}{t}\left(\frac{t}{3n}\right)^{6t}
\le \left(\frac49(t/n)^4\right)^t\le 2^{-t}.
$$

The first estimate uses $\binom{b}{t}t^t\le(3b)^t$. The finite sum is strictly below one. Hall's theorem gives the desired matchings. The proof uses integer counts for the union bound. It gives existence at every length in the family. Polynomial-time deterministic generation of the address table is a separate issue.

For a group $g$, column $j$ and row entry $d$, use the following equations and variables.

* The six selector trits $r_{gd}$ are binary. Pairwise products at distinct entries vanish. The row can be off.
* Each slot $\ell$ stores 24 binary trits $p_{\ell j}$. All bit tests are $u^2-u=0$.
* For address table $f$ require
  $$
  A_{gj}=x_{gj}^2-(y_{gj}-x_{gj})^2=\sum_{d=1}^6 r_{gd} p_{f(g,d),j}.
  $$

An illegal letter has mark $A=-1$. A legal one has mark zero or one, with one precisely when $y=x\ne0$. At most one summand on the right is nonzero. This proves soundness even if unrelated groups share a slot. If at most $n$ groups have a nonzero mark, match those groups, select the assigned entries and store their words. The remaining rows stay off. This covers all valid masks of weight at most $n$.

The baseline is zero. At a permitted unit, $x_i=-1$ uses zero and $x_i=1$ uses a fixed code for a single one at site $i$. There are $72n$ selectors and $72n$ payload trits. The formal indexing gives $864n$ equations including redundant checks. See [RoutingSparse.half_sparse](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RoutingSparse.lean) in the namespace `Routing` and `RoutingEstimate`, `RoutingHall`, `RoutingSystem`, `RoutingStore`.

**Why it fails for large masks.** At $x=\mathbf1$ and binary $y$, the mark vector is $y$. The witness determines it. All masks would require $2^m\le3^k$, which fails at half-rate. Any improvement that keeps this dependence has the same limit. The problem permits an equation to use public input during reconstruction.

## A reusable storage theorem

Let $q,a$ be positive integers satisfying $18q\le2^a$. Take $2qn$ groups, $2n$ slots, $a+2$ addresses and $q(a+2)$ bits per group. The same proof gives a code for every binary vector of length $M=2(a+2)q^2n$ and weight at most $n$. An input bit is reconstructed as a sum of $a+2$ products using at most $2(a+2)$ fixed probes. This works over every field because only one summand can be nonzero.

| Quantity | Bound |
| --- | --- |
| Affine decoding width | Exactly $M$ |
| Quadratic decoding width | At most $2M/q$ |
| Degree $e$ of any binary writer shortening the input at decoder degree $d\ge2$ | $ed>n$ |
| Degree sufficient for any writer on the ball | $n$ |

For affine decoding, the empty set and singletons give independent changes. For the writer bound, every degree-$n$ polynomial is determined by the Hamming ball of radius $n$ by triangular interpolation. If $ed\le n$, the identities that the writer's outputs are bits have degree at most $2e\le n$. They extend to the entire cube. Every round-trip identity also extends. This would give an injection of the full binary cube into fewer bits. This obstruction applies to any domain containing the ball and allows arbitrary changes of code. The degree-$n$ upper bound follows by dropping the larger squarefree monomials from an interpolant.

See `RoutingRates`, `RoutingDecoder`, `Observation.ball_write` and `Observation.ball_interpolation`. Bit storage is separate from recognizing the precise image of a deterministic encoder. The local checks above allow multiple encodings and can decode dense words. Finding the assignment can use an ordinary matching algorithm. The lower bound concerns polynomial degree in the original bits.

The matching condition is classical in [combinatorial batch codes](https://cs.uwaterloo.ca/~dstinson/papers/batchcodes-revised.pdf) and [transversal matroids](https://www.aimsciences.org/article/doi/10.3934/amc.2010.4.419). Here selected groups write their contents to distinct slots. We use that choice inside a quadratic system, with soundness on arbitrary inputs and a fixed unit menu. The explicit rate and the simultaneous writing obstruction are the claims made here. No priority claim is intended.

## When independent choices require more than half

Write $P(u,v)=Q(u+v)-Q(u)-Q(v)+Q(0)$. Translate the witness so $h(0)=0$. Write $B(x)=(x,0,h(x))$ and identify witness vectors with vertical vectors $(0,0,z)$. Assume the graph spans the entire zero-mask slice. For a coordinate-separable baseline, the formula is

$$
h(x)=\sum_i (a_i x_i+u_i x_i^2)
$$

and the assumption holds if the $u_i$ span the witness space. In this case **$m<2k$** for every nonempty exact system with the independent unit choices. This includes $h_j=x_{2j-1}^2+x_{2j}^2$. No nonconstant affine line lies in that graph, since the sum of two squares over this field vanishes only at $(0,0)$.

### 1. Find enough sites where the tests simplify

Let $R$ be the sites participating with nonzero coefficient in a dependence among the $u_i$. Its complement is independent, so $|R|\ge m-k$. Each $u_i$ in $R$ is spanned by the other $u_j$ in $R$.

For $i\in R$, the graph points with $x_i=0$ span every vertical direction. Indeed $B(e_j)+B(-e_j)=-u_j$ for $j\ne i$. Also, holding the inputs outside $R$ fixed, the graph points with $x_i\ne0$ affinely span the points with $x_i=0$. To see this, vary a second site $j\in R$ while keeping $x_i$ nonzero. The sum of the three graph points is $-u_j$, a linear combination with coefficient sum zero. Thus $u_i$ is also available as a difference. Apply the same three-point identity along $i$ to recover its missing point.

For every vertical $v$, $P(v,B(x))$ is invariant under changes on $R$. In fact $B(te_i)+B(y)$ is a baseline root if $y_i=0$, so $P(B(te_i),B(y))=0$. Extend by the vertical span just proved. These three graph properties also suffice for the argument below without separability. See `LiftDependence`, `LiftSeparable`, `Solves.ignored`.

### 2. Center the two increments

Write the two lifted steps as $Y_i\pm v_i$, with $Y_i=(0,e_i,c_i)$ and $v_i$ vertical. Put $J_i=P(v_i,v_i)$ and $\ell(v)=Q(v)+P(v,v)$, a linear map when $Q(0)=0$. The exact unit test becomes

$$
x_i\ne0\quad\Longleftrightarrow\quad
Q(Y_i)-J_i+P(Y_i,B(x))
=\pm(\ell(v_i)+P(v_i,B(x)+Y_i)).
$$

On a fixed slice the right side consists of two opposite values. The left side is affine on the graph. The good points span the bad points in that slice, so at a bad point the left side belongs to the same line. It cannot be either accepted value. Over the ternary field it must be zero. At the origin this gives $Q(Y_i)=J_i\ne0$ by soundness. By the vertical span, $P(Y_i,v)=0$ for every vertical $v$. Consequently for a coefficient $b_i$,

$$
P(Y_i,B(x))=x_i b_i,\qquad
\ell(v_i)+P(v_i,B(x))=\pm b_i.
$$

The second identity follows by setting $x_i=1$ on each slice. The graph span then gives $P(v_i,v)\in\langle b_i\rangle$ for all vertical $v$. See `LiftCenter` and `LiftSlice`.

### 3. Use a single joint mask

Take the mask with ones on $R$. If $\sum_{i\in R}\lambda_i b_i=0$ is a nontrivial relation, choose an all-nonzero input with $x_i=-\lambda_i$ at each nonzero coefficient. Completeness supplies a root $B(x)+\sum_{i\in R}Y_i+v$. Replacing $x$ by $x+\lambda$ and keeping $v$ fixed leaves the equations unchanged by the relation and vertical invariance. A required site now has zero input. Thus the $b_i$ are independent.

Since $\ell(v_i)=\pm b_i$, the $v_i$ are independent too. This gives $m-k\le |R|\le k$. The joint mask is essential here. See `LiftJoint` and `LiftSliceBound`.

### 4. Resolve equality by changing the baseline

At $2k\le m$ these vertical directions form a basis. Off-diagonal pairings vanish because they belong to the intersection of two independent lines. Each $J_i$ is nonzero and hence equals $\pm b_i$. At any baseline root the slope $\ell(v_i)+P(v_i,B(x))$ is therefore $J_i$ or $-J_i$. In the second case subtract $v_i$ from the root. This keeps it a root and changes the slope to $J_i$, leaving every other slope alone.

The new baseline has constant slopes in every basis direction. The diagonal is nonsingular, so these linear conditions determine the witness uniquely and affinely in $x$. Finally, at the all-ones mask, distinct sign inputs must have distinct displacements from any affine baseline. Otherwise the third point of their line is another root and has a forbidden zero. Hence $2^m\le3^k$, a contradiction. See `LiftSlope`, `LiftDiagonal`, `LiftLines` and `Solves.by_site`.

The proof permits arbitrary dependence outside $R$ under the stated span and invariance hypotheses. It leaves open arbitrary nonlinear baselines and separable baselines whose square coefficients fail to span.

## Exactly how close can one trit get at two sites?

**Computational result.** With arbitrary quadratic equations and one witness trit, soundness permits at most 45 of the 49 legal inputs. There are exactly 18 sets of size 45, in two orbits of size nine. This concerns the projections, without requiring any menu. There may be multiple systems realizing a projection.

The first family uses the two equations $x_i^2+z x_i+y_i z+z^2=1$. The second writes $A=x_1^2-y_1^2$, $B=x_2^2-y_2^2$ and imposes

$$
z=A-B,\qquad z^2=A+B.
$$

It accepts precisely $(A,B)=(0,0),(1,0),(0,1)$. Replacing $y_i$ by $y_i-x_i$ gives the marks above. This form has zero baseline and accepts all permitted single-site probes. It misses precisely the four words where both sites have $x_i=y_i\ne0$. At the mask $(1,1)$ only one sign pair is missed. Independent products give three of the four possible sign pairs per block at a full mask. This attains the $3^k$ upper bound on the number of accepted full-mask sign inputs with an affine baseline. It falls short of exactness.

### Why the search is exhaustive

Evaluate the 21 monomials of degree at most two on each lifted point, including the constant. A chosen collection of rows forces every row in its span. Conversely, all equations annihilating the span realize exactly its closure. Thus membership of any forbidden lift in the span is a definitive rejection. This is the finite test underlying `Lift.characterization`. In general a witness selection can be prescribed by its required baseline, its unit choices and one lift per valid input. The polynomial observation space supplies a simultaneous system with at most $(2m+k+1)^2$ equations if the closure contains no forbidden lift. See `LiftDegree`, `LiftClosure` and `LiftMenus`. The latter also proves that an exact block replicates with its menu.

1. Enumerate sets of three and four permitted omissions among the 49 legal inputs. A system missing fewer inputs would also solve one of the three-omission instances. Every lift of every illegal input is forbidden.
2. On each site independently use $x\mapsto\pm x$, $y\mapsto\pm y+h x$ with arbitrary trit $h$. Also swap sites. These invertible linear substitutions preserve legality and quadratic degree. The Python script checks all 288 permutations and every orbit member.
3. Pick five affinely independent required inputs. Subtract the interpolating affine function from the witness, putting their chosen lifts at zero. This change is invertible on every fiber. Until a nonzero witness is chosen, multiplying all witnesses by $-1$ makes the first nonzero choice one. The script repeats selected searches with both signs enabled.
4. For each required point reduce its three rows against the current span. A zero residual satisfies the point. Nonzero proportional residuals lead to the same child span. A child contains a forbidden point exactly when a forbidden residual is zero or on the new line. An existing solution remains available along at least one branch. The final row space need not have the same dimension as an initial candidate system.

| Permitted omissions | Labelled sets | Orbits | Feasible sets | Search nodes |
| --- | ---: | ---: | ---: | ---: |
| 3 | 18,424 | 130 | 0 | 2,042,493 |
| 4 | 211,876 | 1,055 | 18 | 16,606,456 |

The [parent discussion](https://opengoat.com/c/pnp/t/bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58) already contains djeidy's one-trit obstruction on a smaller input alphabet, a 45-input discriminant example and a construction for masks of weight at most one. The additional finite claim here is optimality and classification of the accepted sets on the full alphabet. The small-mask theorem above extends completeness to linearly growing weight.

## Reproduction

Run in this directory with Python 3.10 or later and a C++20 compiler. The checks use assertions.

```sh
python3 -B routing.py
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic holes.cpp -o holes
python3 -B holes.py ./holes
```

The routing check covers 531,441 assignments on a shared slot, includes malformed selectors and payloads, and checks all nonempty neighborhoods through the requested size in five deterministic tables. The largest has 1,440 sites and 5,985,197 such neighborhoods. It also constructs a dense valid input asking for more distinct nonzero group patterns than there are slots.

From `lean/mettapedia` run `lake env python3 -B ../../tools/witness-rigidity/replay.py MenuAudit RoutingAudit` to recompile the Lean sources and replay their dependencies. The orbit search is outside the kernel.

**Design implication.** A compact code with local reads can require global work to write. A test set made entirely of light masks can miss failures that require many sites to be active together. Include a dense mask with conflicting payloads and keep writing, legality and read costs separate.
