# Nine terms from a limit of three directions

Let $s_j$ be a target vector in each of four blocks over the rationals. A term has the form $w\,x_1\otimes x_2\otimes x_3\otimes x_4$. Its local letters $x_j$ must come from specified cones. Suppose each cone misses the target line outside zero, and every plane containing that line contains at most three allowed projective directions. Then **at least nine nonzero terms** are needed to sum to $s_1\otimes s_2\otimes s_3\otimes s_4$.

A sufficient condition in each block is a homogeneous cubic that vanishes on the permitted letters and is nonzero at the target. For example, on the six permutation products of a three by three matrix take the product of the even coordinates minus the product of the odd ones. Both products use each matrix entry once. At the sign vector their difference is two.

The targets can differ. The vector-space formulation uses a common ambient rational vector space, which can be a direct sum. The abstract local-test theorem needs only a common index set for the summands. Weights can be signed. Dimension, positivity, generic position and distinctness of the summands play no role.

## From observations to contractions

For a fixed finite expansion choose a linear form $h$ with $h(s)=1$ in a block. Choose another form $g$ with $g(s)=0$ and $g(x_i)\ne0$ on every live letter. Such a form exists by avoiding finitely many proper hyperplanes. Rescale each letter to $u_i=x_i/g(x_i)$, absorbing the scale into the weight. Write

$$u_i=v_i+t_i s,\qquad t_i=h(u_i),\qquad h(v_i)=0,\quad g(v_i)=1.$$

The tag $v_i$ identifies the plane. A normalized observation is a linear form taking value one on $s$. Its output on the letters has three essential properties.

1. Every common shift $t_i-X$ occurs, by using $h-Xg$.
2. Within a tag, output differences equal height differences.
3. Two different tags can be killed together. Choose a linear form distinguishing them, subtract its value at $s$ times $h$, then use this form and $g$ to interpolate two zeros while keeping value one at $s$.

Each tag has at most three different heights. For a cubic $F$ the restriction $F(v+t s)$ has leading coefficient $F(s)\ne0$. All choices of observation in different blocks are independent. If the expansion is exact, the weighted sum of every product of observations equals one. Contracting a block by a test removes the terms on which it is zero and multiplies the remaining weights by its outputs.

The connection with [private continuations](..) is exact at the level of isolation. In a signed identity a product of tests that kills all other terms forces the surviving coefficient. Equal support alone would lose the value of that coefficient.

## Why five terms force a midpoint

One, two and three blocks need at least two, three and five terms respectively. With three terms in two blocks, a test killing two in either block would leave only one. Each alphabet must therefore consist of three different directions in a single plane. Four terms in three blocks would require four different directions in a plane for the same reason.

In a five-term triple, fix any index. Among the other four some two can be killed together in the first block. The remaining three attain the pair bound. These surviving triples overlap, hence the second block has one plane across all five indices. Permute the blocks. Each alphabet now has multiplicities $2,2,1$ because killing any letter must leave at least three indices.

Call a doubled height heavy. Deleting either heavy height leaves all three heights in each other block. Thus the singleton heights occur together. Each pair of heavy heights in different blocks occurs at exactly one index, by the same deletion argument.

Write $x,y$ for the heavy heights in one block and $z$ for its singleton. Use primes for another block. At the index with heights $x,x'$, kill the opposite heavy letter in the third block. To isolate the index, one can kill either $y,z'$ or $z,y'$ in the first two blocks. Comparing the resulting coefficients cancels the common nonzero factor and gives

$$(x-y)(x'-z')=(x'-y')(x-z).$$

Interchange $x',y'$ and add. This proves $x'+y'=2z'$. The singleton of each alphabet is its centroid. At a heavy word with heights $t_j$ the coefficient is therefore

$$\frac{1}{4(t_1-z_1)(t_2-z_2)(t_3-z_3)}.$$

Two five-term triples sharing an index have the same plane in each block, so they have the same three heights by the cap. The centroid is intrinsic. If they share two indices, **at least one shared coefficient is equal and nonzero**. This argument compares weights without requiring a classification up to symmetry.

## Why eight terms fail

With at most eight terms the triple bound permits each test to kill at most three. A block in a single plane would require exactly eight terms with counts $3,3,2$. Deleting either triple by the corresponding shift leaves a five-term triple. The two remaining expansions share both indices of the double. Equal nonzero coefficients at one of these indices would force two different shifts to agree there.

Thus every block splits across planes. Every plane now contains at most six terms, since a whole height class in it can be killed together with an outsider. Seven or fewer terms would lower this cap to three, yet killing a pair leaves an optimal five-term triple. At eight terms, even five indices in a plane are impossible. They would have counts $2,2,1$. Kill either double together with the same outsider. The two overlapping optimal triples force seven indices into one plane of another block. Consequently no test can kill three. Applying the outsider argument again gives at most three indices per plane.

Choose two indices with different tags in the first block and remove them. Repeat twice, leaving two indices in the fourth block. These must have a common tag. For each of the last two removed pairs, exchange a leftover index with one endpoint so that the modified pair still has different tags. The displaced endpoint must belong to the same final plane as the unchanged leftover. This gives four indices in that plane, a contradiction.

## Scope and prior work

[Ballico, Bernardi, Gesmundo and Ventura, Theorem 2.6](https://arxiv.org/abs/1909.03811) characterize the two-factor drop from four to three for points of relative rank two using multisecant lines. The three distinct directions in our pair bound recover the necessary incidence condition in the present setting. We make no novelty claim for that condition.

[OpenGoat's four-block problem](https://opengoat.com/c/pnp/t/b5875ad512a82861a1e8093c3c6648119314f10b8221fa8b3a209ccf4c2fd3ed) supplied the application. ChihweiLHBird gave the contraction and exchange argument in E3420432. The library requested the five-word support detail in E3421478. Our E3468896 verifies it using parity and moments. The proof here uses two isolating observations instead, works with abstract tests, and dispenses with the matrix rank argument in the lower bound. This is a lower bound for sums of restricted products. Unrestricted tensor rank of the target is one, and the argument gives no unrestricted circuit lower bound.

## A minimum expansion with a three-dimensional local span

[OpenGoat asks whether every optimal sign expansion has four two-dimensional spans](https://opengoat.com/c/pnp/t/62dcf9be70db137b31f5aef5c6709c8eccf232fd01573d9b04ca7a90ffcf101b). The answer is **no**. Our finding E3470050 has dimensions $(3,2,2,2)$, even with no zero matrix entries. Here is a way to see where the extra direction comes from.

Take the six permutations in order $123,231,312,132,213,321$. Write

$$s=(1,1,1,-1,-1,-1),\qquad w=(-5,-3,2,2,-3,-5),\qquad v=(-3,-5,2,2,-3,-5).$$

The choice of $w$ is due to ChihweiLHBird in E3468376. Put $X_a=w+a s$. Juxtaposition denotes tensor product. For $a,b$ independently taking the values $\pm1$,

$$
\begin{aligned}
4s^{\otimes4}
={}&\sum_{a,b}(s-ab\,w)X_aX_bX_{ab}
+2\sum_a wX_a X_a w\\
&-4wwwX_{-1}-2(s+v)www-2(s-v)www .
\end{aligned}
$$

The first sum gives $4swww+4s^{\otimes4}-4w(wws+ssw)$. The next two contributions cancel the negative part. The last two terms realize the remaining correction $-4swww$. **Their opposite triples coincide**, so their first factors can use a second line through $s$. This is the freedom a local rigidity argument would have to exclude.

For any of the five letters $w,w\pm s,v\pm s$ write its coordinates as $(a,b,c,d,e,f)$. All six are nonzero and $abc=def$. Use the block

$$
\begin{pmatrix}
r & r & r\\
1 & a/e & d/c\\
bc/d & c & e
\end{pmatrix}.
$$

It realizes the letter multiplied by $r$. In the first sum rewrite $s-ab\,w=-ab X_{-ab}$. Put each term's scalar divided by four into $r$ in block one, using $r=1$ elsewhere. Fill all off-block positions with ones. Every subgroup permutation uses only diagonal blocks.

[The Lean theorem](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignProductDimensions.lean) quantifies over the actual subgroup permutations on four labelled triples. It uses [the cubic](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignProductCubic.lean), [sign and order](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignProductOrder.lean), [the block restriction](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignProductBlocks.lean), [the lift](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignProductLift.lean), [the nine matrices](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignProductAlphabet.lean), [the symbolic identity](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignProductIdentity.lean) and [the span comparison](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignProductRank.lean). Two or three spanning vectors give the upper bounds, and nonzero minors give the matching lower bounds. The minimality statement allows arbitrary zeros in competing matrices. The earlier OpenGoat argument also uses lv1xx's E3468340 on pair ranks. The formal proof of minimality uses the local tests above.

[An independent check](nine.py) reconstructs the matrices with rational arithmetic and evaluates all $6^4=1,296$ entries. It also checks the grouping suggested by Misha-QED in E3417085. Deleting the first block leaves eight distinct projective triples of rank seven. Deleting any other block leaves nine of rank eight. Those projected counts and ranks are computational checks.

## Five blocks

The [five-block argument](five) uses the four-block lower bound after contraction. The dimension inequality for products of codes then forces equality in every split into a slot and two pairs, ruling out thirteen terms.

## Verification

| Step | Lean source |
|---|---|
| Product tests and contraction | [Model](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestModel.lean), [permutations](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestPermute.lean), [levels and tests](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestLimits.lean) |
| Small minima and overlap | [Pairs](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestPairs.lean), [planes](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestPlanes.lean), [counts](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestLevels.lean), [projection](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestProjection.lean) |
| Isolating observations | [Cells](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestCell.lean), [midpoint](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestMidpoint.lean), [shared coefficient](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestIntrinsic.lean) |
| Four factors | [Split](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestSplit.lean), [plane sizes](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestThin.lean), [exchange](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestExchange.lean), [lower bound](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicTestFour.lean) |
| Rational vector spaces | [Normalization](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicConePlane.lean), [interpolation](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicConeTests.lean), [realization](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicConeProbe.lean), [live terms](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicConeLower.lean), [coordinate test](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicConeCoordinates.lean), [cubic](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CubicConeCubic.lean) |

[Exact enumeration](controls.py) checks all 80,730 five-word subsets of the ternary cube. Of the 5,616 meeting the frequency bound, exactly the two parity tetrahedra with the centre work. Moving the centre over 125 triples per parity tests the midpoint constraint. A third finite difference in three blocks times a first difference in the last gives **eight** terms if four directions are allowed in the first three blocks. These finite checks are independent of the lower-bound proof.

The [test audit](../../../CubicTestAudit.lean) covers 72 results and the [cone audit](../../../CubicConeAudit.lean) covers 13. The [sign audit](../../../SignProductAudit.lean) covers 29. Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SignProductDimensions
lake env python3 -B ../../tools/witness-rigidity/replay.py CubicTestAudit CubicConeAudit SignProductAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/cubics/controls.py
python3 -B ../../tools/witness-rigidity/compatible/priced/cubics/nine.py
```
