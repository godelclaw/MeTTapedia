# Fourteen terms are necessary on five cubic cones

**[Lean proves the exact minimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignFiveOptimal.lean) for sign on five disjoint triples.** `SignFive.no_thirteen` allows arbitrary rational entries. `SignFive.optimal` combines the universal lower bound with ChihweiLHBird’s explicit fourteen matrices, whose entries are all nonzero. The identity uses ordinary matrix entries and the actual sign of each permutation on the fifteen positions. It is required only on the block subgroup.

Let $s_j$ be five nonzero rational target vectors. In each slot permit arbitrary nonzero vectors from a cone on which a homogeneous cubic $F_j$ vanishes with $F_j(s_j)\ne0$. Then a rational expansion of $\bigotimes_j s_j$ as a weighted sum of permitted products needs **at least fourteen terms**.

In particular thirteen rational matrices cannot realize sign on five disjoint triples, even with zeros. In permutation order $123,231,312,132,213,321$, take $F(x)=x_1x_2x_3-x_4x_5x_6$. The six products of a three by three block satisfy $F=0$ since both monomials use every entry once. At sign, $F=2$. Only the diagonal blocks contribute. ChihweiLHBird's [fourteen-word identity](https://opengoat.com/c/pnp/t/55c08700798db32ebbe9d9b218d3377e2fbe2abab1b891e87e0c063690769aba) attains the bound. The proof uses the [nine-term theorem for four slots](..) and the five-term rigidity statement there. All ranks are over the rationals. A slot can be restricted to the finite span of its listed vectors.

## Codes of a minimal dependence

Assume a shortest expansion has $n\le13$ terms. Remove any terms with a zero factor or weight. Adjoin the target as column $o$ and write $N=n+1$. The $N$ product columns form a circuit, meaning a minimal dependent family. Indeed the original terms are independent by minimality, and the relation including the target uses every term.

For each group $H$ of slots use the code on the $N$ positions obtained by evaluating all linear forms on the corresponding partial products. Use the same letter for this code and write $r_H=\dim H$. The product of codes denotes the span of coordinatewise products. Disjoint groups give the code of their union by this operation. Complementary codes are orthogonal with respect to the diagonal pairing weighted by the nonzero circuit coefficients, so their dimensions sum to at most $N$.

A projected code is **connected** if it has no direct sum decomposition over a nontrivial partition of the positions. Every projected code here is connected. A splitting over a partition of the coordinates would be preserved by multiplication with the remaining codes, whereas the full code is a hyperplane with a relation nonzero everywhere. Equivalently, the only coordinatewise multipliers preserving a projected code are the constants. Indeed such multipliers preserve the full code, so multiplying its unique relation gives a proportional one. Thus [Mirandola and Zémor, Theorem 3.3](https://arxiv.org/abs/1501.06419), over arbitrary fields, gives

$$r_{HK}\ge r_H+r_K-1$$

for any disjoint groups. We use this also for circuits obtained by replacing disjoint subfamilies by their weighted sums when these sums are pure products. Such a replacement preserves minimal dependence, since a new relation expands to a relation among the original columns.

For a set $S$ of positions let $r_H(S)$ be the dimension after restriction and let $\delta_H(S)$ be the dimension of words supported inside $S$. Thus $\delta_H(S)=r_H-r_H(S^c)$. For every proper nonempty $S$, connectedness gives $\delta_H(S)\le r_H(S)-1$.

## Local restrictions

For a single slot $C$, a projective hyperplane missing the target contains at most $n-9$ terms. Contract against its defining form and use the four-slot bound. In particular $n\ge10$. On a projective line through the target there are at most three different permitted directions by the cubic. If a slot had rank two, some direction would occur at least $\lceil n/3\rceil>n-9$ times. Thus every slot has rank at least three. In each slot some two directions span a projective line avoiding the target, so $n\ge11$.

We use directions as projective points, so a projective line is the projectivization of a two-dimensional vector space. A direction of multiplicity $m$ can be killed together with any direction outside its line through the target. Hence $m\le n-10$, and multiplicities from different such lines sum to at most $n-9$. There are at least seven different nontarget directions in each slot. Indeed for $n=11$ they are all simple. For $n=12$, six directions could accommodate at most nine terms since doubled directions must share one target line. For $n=13$ six directions of multiplicity at most two give at most twelve terms. If a triple occurs, directions outside its target line are simple, again allowing at most twelve. A line through the target carries at most nine terms. Any projective line missing the target carries at most $n-9$, by extending it to a hyperplane.

## A repeated direction in an equality case

Let a slot $C$ of rank three be given. Let $H$ be a nonempty group of other slots, and $U$ a full-support code containing the remaining group (with no rescaling beyond the circuit pairing). Assume $CH$ and $U$ are orthogonal and

$$r_H+r_U=N-2.$$

Here $U$ can be the whole orthogonal complement of $CH$. It is connected because any multiplier preserving $U$ also preserves its orthogonal complement, which is $CH$ by the dimension bound above.

Let $S$ be all positions at a single repeated $C$ direction, of multiplicity $m$. It omits $o$. We claim

$$\delta_H(S)+\delta_U(S)=m-1,\qquad r_H(S)+r_U(S)=m+1.$$

First contract by a linear form vanishing exactly on this direction among the listed points. Restricted to $S^c$ this gives a nondegenerate pairing under which the two punctured codes are orthogonal. Their rank sum is at most $N-m$. Equality would make them exact orthogonal complements. Then ratios of any other such vanishing form to the chosen form preserve the punctured $H$ code. Choose the numerator independent of the denominator. The level sets of the ratio are precisely the projective lines through the repeated point, with $S$ removed. By polynomial interpolation the mask of each group preserves the punctured code.

As the slot has rank three, choose one such group on a line avoiding the target. It is nonempty and contains at most $n-9-m\le2$ points. The mask says that, after the contraction, these terms sum to zero on the four remaining slots. Indeed one can mask the restricted $H$ observation and pair it with the complementary observations contained in $U$. A singleton is impossible. With two points the other four factors are proportional block by block. The combined term is nonzero by minimality and has its $C$ factor at the repeated direction, the unique point of the chosen line killed by the contraction. It is therefore a permitted single term, a contradiction.

So the punctured rank sum is at most $N-m-1$, giving $\delta_H+\delta_U\ge m-1$. Conversely $\delta_H+r_U(S)\le m$ by pairing inside $S$ with a form nonzero there, and similarly with the two roles interchanged. Connectedness now forces both claims, including $\delta_H=r_H(S)-1$ and $\delta_U=r_U(S)-1$.

A useful further consequence is that the sum of the weighted outer products of the $H$ and $U$ columns on $S$, normalized to a common $C$ letter, has rank one. On $H|_S$ the pairing with $U|_S$ has kernel precisely the supported subcode, by the dimension equality. Its codimension is one.

## A plane code cannot grow by only two

Here is the only projective calculation needed. Suppose a rank-three slot $C$ has at least eight projectively distinct columns including the target, with no three of these collinear. Retain one copy per direction. Suppose $H$ has dimension $h\ge3$, full support and

$$\dim CH=h+2.$$

Assume $H$ contains no word of weight one or two and there are at least eight positions left after deleting $h-3$ of them. These assumptions are impossible.

First every $h$ columns of $H$ are independent. If some hyperplane contains at least $h$ columns, extend their span if needed and take all columns on a hyperplane spanned by $h-1$ independent ones. Their $CH$ rank is at least $h$. Indeed the corresponding $h-1$ products are independent and an extra product cannot belong to their span. Expanding its $H$ vector in the basis would force its $C$ direction to coincide with a basis direction. Outside the hyperplane at least three indices remain by the weight assumption. Contracting by the defining functional gives three further independent directions in $C$. This contradicts $h+2$.

Now shorten $H$ by imposing zeros at $h-3$ positions away from the target and deleting them. The resulting three-dimensional code $B$ has every three columns independent. The deleted product columns are independent as well, so $\dim CB\le5$ on the retained positions.

On any $2d+1$ positions the $d$th product power of $C$ has rank $2d+1$. To isolate one position, pair the other $2d$ and multiply forms killing those pairs. No three columns are collinear.

Choose **any two positions** on the shortened set. Take a nonzero word $f$ of $C$ and a nonzero word $g$ of $B$ vanishing on these two positions. Neither vanishes anywhere else. In $CB$ the space of words vanishing there has dimension at most three. It contains $f B$ and $g C$, each of dimension three. Hence the two coincide. Off the chosen positions, $B$ is a diagonal rescaling of $C$. The square $C^2$ therefore has rank at most five after deleting any two positions. It has rank at most five globally, since six independent columns could be retained while deleting two others.

Now choose a basis $f,u,v$ of $C$ where $u,v$ restrict to the two coordinate units on the chosen pair. The subspace of $C^2$ vanishing at both positions equals $f C$ by dimension. In particular $uv\in f C$. Hence $C^3$ is spanned by $f C^2,u^3,v^3$, of total dimension at most seven. Any seven nontarget positions already have rank seven. Yet evaluating the separating cubic gives a word of $C^3$ supported exactly at the target. This is impossible.

This is the dimension-three case of the mechanism behind [the code version of Vosper's theorem](https://arxiv.org/abs/1501.06419). The argument above uses rational coordinates directly.

### A sharp version with distance two

The [formal theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurMDSDistance.lean) only needs minimum weight **two** for $H$. Precisely, let $C,H$ have full support and take any set $T$ of at least $h+5$ sites containing $o$. Suppose on $T$ that $C$ has dimension three, any three columns are independent, and $C^3$ contains a word isolating $o$. If $H$ has dimension $h\ge3$ and no word supported on a singleton on $T$, then

$$\dim (CH)|_T\ge h+3.$$

To see the improvement, the preceding calculation settles minimum weight at least three. Otherwise take a word of weight two with support $P$. The product contains both coordinate units on $P$ by independence in $C$. Deleting $P$ loses at most one dimension of $H$, since deleting either one site loses none. On the remaining set $S$, the [elementary product bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurMDSGrowth.lean) gives rank at least $\min(|S|,r_H(S)+2)\ge h+1$. Adding the two units proves the claim. The product bound follows by extending an independent set of $H$ by any two additional sites in $CH$. To isolate an added site, choose an $H$ observation nonzero there and supported on at most one member of the independent set. This is possible by expanding the new column in the independent set or separating it from their span. Multiply by a $C$ form killing that member and the other added site.

Both bounds are attained for every $h\ge3$. At the sites $0,\ldots,h+4$ take $C$ generated by $1,x,x^2+e_0$, with $e_j$ denoting a coordinate unit. The perturbed point at zero lies above the intercept $-ab$ of any secant through positive $a,b$. The cubic isolates zero by subtracting $x^2$ from the perturbed row and padding with units. Generate $H$ by $1,x,\ldots,x^{h-2},e_0+e_1$. Its minimum weight is two by the polynomial root bound outside the pair. Away from the pair the product consists of polynomials through degree $h$, and both units on the pair occur. The rank is exactly $h+3$. Replacing $e_0+e_1$ by $e_0$ gives rank $h+2$ by the same calculation with one site removed. The [checks](check.py) test both constructions at $h=3,\ldots,9$.

## A rank bound for simultaneous merges

Here is a reusable version of the argument about replacing products. Let $A,B$ be rational full-support codes with connected product $D=AB$. For a set $S$ of positions fix nonzero weights $w_i$ and put $\mu_S(z)=\sum_{i\in S}w_i z_i$. A merge replaces the coordinates on $S$ by the single value $\mu_S(z)$ repeated throughout $S$. Use any disjoint family $\mathcal F$ of nonempty sets, subject to two local hypotheses at each set.

* **Kernel inclusion.** Every vector supported on $S$ with $\mu_S(z)=0$ belongs to $D$.
* **Rank one.** The pairing $\mu_S(xy)$ on $A\times B$ is nonzero and factors as $L_S(x)R_S(y)$ for linear forms supported on $S$.

For any untouched positions $U$, the [merge bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurMergeBound.lean) gives

$$
r_A(U)+r_B(U)+\sum_{S\in\mathcal F}(|S|-1)\ \le\ r_D+1.
$$

Indeed, write $M$ for one merge. The first hypothesis gives the exact rank loss $|S|-1$. The second makes $M(D)$ the product of the two codes merged by $L_S,R_S$, both still of full support. Every multiplier $p$ preserving $M(D)$ is constant on $S$, because all words are constant there and some are nonzero there. Thus $M(pz)=pM(z)$. For $z\in D$, this value belongs to $M(D)$, so $pz$ differs from a word of $D$ by a vector in $\ker M\subseteq D$. Hence $p$ preserves $D$ and is constant everywhere. This proves connectedness after merging. Each remaining merge has disjoint support, so its local hypotheses persist. Apply the product inequality at the end and use the unchanged observations on $U$.

One way to check the hypotheses is by [weighted orthogonality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurPairKernel.lean). If $\delta_D(S)\ge |S|-1$ and every supported test annihilates the weighted sum, dimension gives kernel inclusion. For rank one, suppose $A$ and $B$ are orthogonal for the full weighted pairing. Then $\mu_S(xy)$ kills all $x$ supported in $S$. If these supported words have codimension one in $A|_S$ and the pairing is nonzero, every local two by two minor vanishes. In the five-slot proof this criterion can be applied to larger factors before restricting back to $A,B$.

This uses the connected-product bound of [Mirandola and Zémor](https://arxiv.org/abs/1501.06419). The [tensor splitting theorem of Lovitz and Petrov](https://arxiv.org/abs/2103.15633) gives a related rank bound from connectedness of a family of product tensors. The additional step here is to keep track of which independent losses survive a disjoint family of contractions, with the factor ranks measured only on the untouched sites.

The [finite controls](merge.py) use pairs of columns from $p(t)=(1,t,t^2)$. Five untouched positions and either two pairs or one triple with perturbations in the first factor attain equality at $8$. The program checks connectedness against every bipartition. Duplicate product columns can have a pure sum without kernel inclusion. Conversely six unperturbed positions with Lagrange weights give kernel inclusion on a chosen pair but a rank-two sum. In both controls omitting the failed condition would predict $7\le6$.

## Every pair has rank at least six

Suppose $CB$ has rank five or less. By the product inequality both slots have rank three and the pair has rank five. Apply the repeated-direction argument with $H=B$ and $U=(CB)^\perp$ for the circuit pairing. No nonzero $B$ observation can be supported inside such a class. In fact if the support is contained in a repeated $C$ class of size $m\le n-10$, the other $n-m\ge10$ terms and the target would lie on a single $B$ line. Thus $B$ is constant projectively on each repeated $C$ class. The reverse holds as well.

If three distinct $C$ directions lie on a line, let $S$ contain all positions of that line. The corresponding products have rank at least three since the $B$ directions are also distinct. Indeed a third pure product cannot lie in the span of two differing in both slots. Contracting by the line equation shows $r_B(S^c)\le2$. Thus the remaining $B$ points are collinear.

If the $C$ line misses $o$, the remaining $B$ line contains the target and at least nine ordinary indices. It must have exactly nine, made up of three triples. The same three triples in $C$ must also lie on a common target line by the multiplicity constraint. If the $C$ line contains $o$, at least four distinct $B$ directions lie outside $S$, so their line misses the target. Then $S$ contains at least nine ordinary indices, forcing the same three triples in both slots. Either way $n=13$ and the remaining four indices lie outside the triple plane in each slot.

In $C$ kill one triple together with an outsider. In $B$ kill a different triple together with a different outsider. Exactly five terms survive. Every surviving set therefore uses a single plane through the target in each of the other three slots, by five-term rigidity. One can retain any of the triples and any two outsiders. These sets cover the expansion and are linked by overlaps, forcing a whole slot into one plane, impossible.

Consequently no three distinct directions in either slot are collinear. After keeping one representative per common direction class, at least eight positions remain including $o$. The preceding plane-code argument with $h=3$ rules this out.

### How the geometric tests arise from codes

The [formal implication for equal partitions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurNineSix.lean) only needs equality of the two equivalence relations on column indices. The two alphabets may have unrelated coordinates.

Normalize each single code $A$ to contain the constant word. Its cubic hypothesis is exactly that $A^3$ can isolate $o$. For a cone given by a homogeneous cubic, this follows by evaluating the polynomial one monomial at a time. Choose $v\in A$ with $v_o=0$ and all other entries nonzero. This is possible by finite avoidance, since any column identical to the target on $A$ would also be identical on $A^3$. For $i\ne o$ the [chart](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurLetterChart.lean) records

$$
\mathrm{tag}_i(x)=(x_i-x_o)/v_i,\qquad \mathrm{height}_i=1/v_i.
$$

On a fixed tag, each $x_i/v_i$ is affine in height with slope $x_o$. Hence for a cubic word $z$ the values $z_i/v_i^3$ are cubic in height with leading coefficient $z_o$. The separating word gives [at most three heights](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurLetterCubic.lean). Taking tests with $x_o=1$ recovers the [four-slot interface](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurLetterProbe.lean). The [contraction lemmas](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurLetterContraction.lean) absorb the common scale factors into the coefficients.

The counting step uses [a saturated direction or uniform slack](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurShapeSeven.lean). If a direction attains $n-10$ copies then every direction off its target line occurs once. Otherwise each has at most $n-11$ copies. Both alternatives give at least seven ordinary directions. In the nine-position case the [survivor proof](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurNineSurvivor.lean) fixes any outsider. Each ordinary position can be kept together with that outsider, forcing a common tag across the whole relation.

The [independent control](lines.py) uses a two-line configuration with the stated multiplicities. It realizes local rank three and square rank five, but the cube cannot isolate the target. Its 18 possible five-position survivor sets link every position to each chosen outsider.

## The equality cases force one slot to be simple

For any split $C,H,U$ into one slot and two pairs,

$$N\ge r_{CH}+r_U\ge r_C-1+r_H+r_U\ge14.$$

All inequalities are equalities. Thus $n=13$, each local rank is three, every pair has rank six and every triple has rank eight.

A triple of identical directions in one slot $C$ is impossible. On its set $S$, the ranks of the two opposite pairs add to four in every pairing. Some pair has rank three on $S$. To see this, if a slot has three distinct values, pairing it with any nonconstant slot gives three independent products. If it alone varies, the full independence on $S$ gives the same conclusion. If all varying slots take two values, two of their binary partitions must differ to distinguish all three columns. These two slots give three different members of a product basis.

Call that pair $AB$. The other two slots are constant on $S$. The weighted sum of the three products is pure, since splitting $A$ and $B$ across the other pairing gives rank one by the repeated-direction argument. Replace the three products by this single product. The $AB$ rank drops by two. Indeed the supported part has dimension two, and every supported test annihilates the replacement by the circuit relation, since the complementary factors are constant there. Both $A$ and $B$ still have rank three since there are ten untouched terms and the target. The product inequality for the new circuit requires pair rank at least five, contradicting the rank of four.

Now any two terms coinciding in a slot differ in just one slot. Otherwise split two varying slots across the opposite pairs. Each pair would have rank at least two on those indices, contradicting the required sum of three. Two such coincidences on different pairs of indices cannot overlap, since that would give a triple in at least one slot.

Even two disjoint coincidences are impossible. Choose a pair of slots $AB$ containing both varying slots, adding a spare slot if necessary. Replace each pair of terms by its sum, again pure. There are two independent supported tests on $AB$, one for each pair, annihilating the combined columns. Thus the new $AB$ rank is at most four. The nine untouched terms still span three dimensions in each slot since a target line now has at most six terms. This again contradicts the product inequality.

Choose $C$ with all its directions distinct. If a pair coincides somewhere, choose the slot in which that pair differs. For a line through at least three $C$ points take all its positions $S$. There are at most four, by the cubic on a target line and by the four-slot lower bound otherwise. Contracting by the line equation shows that the two remaining pair codes on the complement have ranks adding to at most $14-|S|<12$. Hence one of these codes has a nonzero test supported on $S$.

This gives a dependence on at most four columns of $C$ times the other pair. A relation with all coefficients nonzero on $k$ terms forces the two participating ranks to sum to at most $k$ by diagonal orthogonality. For $k=1,2$ this fails since the $C$ directions are distinct. For $k=3$ the other pair would have rank at most one. For $k=4$ it would have rank at most two. In the latter case each of its slots takes at least three directions, and there are three indices distinct in both slots since there is at most one repeated pair of positions anywhere. Their three products are independent. Hence no such line exists.

Finally take any pair $H$ outside $C$. No word of $H$ has weight one or two since it would give a dependence among at most two columns in the complementary triple including $C$. Apply the plane-code argument with $h=6$ and $\dim CH=8$. Shortening leaves eleven positions. This final contradiction proves the bound.

### Why the equality argument works for abstract codes

The [minimality condition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCircuitModel.lean) is taken over all five-tuples of codes on the same positions, each containing the constant word and admitting a cubic spike at $o$. An alternative relation with a nonzero coefficient at $o$ and a zero coefficient elsewhere would allow [deletion of a position](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCircuitDelete.lean). This gives both [independence on proper subsets](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCircuitIndependent.lean) and the [two-term replacement rule](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCircuitCombine.lean). Reassigning an ordinary direction to another ordinary direction preserves the cubic spike.

Here is the key step of the [puncturing proof](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurRepeatPuncture.lean). Kill one repeated direction at $k$ with a word $f$ that vanishes nowhere else except at its copies. Choose a second word $g$ killing it and an outsider but missing $o$. If the punctured ranks saturated orthogonality, the mask of the zero set of $g/f$ would preserve the punctured code. The same mask works for **every** contraction vanishing at $k$. On the resulting one or two outside sites the first contraction gives a dependence in the other four factors. One site is impossible. On two sites $i,j$ the other four factors have identical columns since they contain the constant word. Applying the masked relation to $x-x_k 1$ for each word $x$ of the first factor gives

$$w_i x_i+w_j x_j=(w_i+w_j)x_k.$$

Thus a single ordinary direction replaces the two sites. This proves strictness and gives the [local ranks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurRepeatLocal.lean). The [pair bound and global equalities](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurRepeatSix.lean) follow.

The [triple proof](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurTripleExclude.lean) uses a shorter route to the spanning pair. If no pair spans three positions, every pair product there has dimension at most two. Each such product equals one of its factors. Indeed, both factors are contained in the product and if the first has rank one it consists of constants. Choosing one factor from each of the two opposite pairs would then recover the entire four-factor product on those positions. Its dimension is three by circuit independence, a contradiction. The spanning pair gives a [valid merge](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurTripleMerge.lean) and the rank bound rules out the triple.

The [nonminimal control](lines.py) has six positions and product rank four. After puncturing a repeated direction, the ranks saturate the bound $2+2=4$. Both remaining pairs merge at the repeated direction, illustrating why minimality is used.

## The matching upper bound for sign

For the specific [five-triple question](https://opengoat.com/c/pnp/t/42e9f4462688866159d0f40a7c7c6c3e1f1df2d30daba1888e01ef396e6008ba), Emenowicz E3422348 gives the reduction to the cubic. Only necessity of the cubic equation is needed for the lower bound. For the upper bound we use points with full support, where the [rational lift](..) is explicit.

Set $a=w=(-5,-3,2,2,-3,-5)$, $b=s+w$, $c=s-w$ with $s=(1,1,1,-1,-1,-1)$. Write concatenation for tensor product. ChihweiLHBird's E3413609 identity is

$$
\begin{aligned}
8s^{\otimes5}={}&-8aaaaa+8abaaa-4(aabba+aacca)+4(baaab+caaac)\\
&+bbbcb+bbcbb+ccbbb+ccccb+bcbbc+cbbcc+cbcbc+bcccc .
\end{aligned}
$$

To check it, view each of the last eight terms as a string of five signs using $b=s+w$ and $c=s-w$. They run once over the sign vectors with product $+1$ on positions $125$ and $-1$ on $234$. Averaging leaves the constant character and the three characters on $125,234,1345$ with coefficients $1,-1,-1$ respectively for those three supports. In the tensor expansion these supports mark the positions occupied by $w$. The first six terms cancel precisely the three extra words after division by eight. Each matrix is obtained by lifting its five letters and including its scalar in the first block. The test on the subgroup is independent of off-block entries.

The lower bound concerns sums of products constrained separately in each slot. General circuits may reuse arbitrary linear combinations and intermediate products. No lower bound on those circuits or complexity-class separation follows.

### From observations to the matrix statement

| Mathematical step | Checked statement |
|---|---|
| A pair of positions can coincide in only four of the five factors if it coincides anywhere | [Exactly one factor varies](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurDoubleVary.lean) |
| The pair is unique across all five factors | [Two merges](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurDoubleUnique.lean), [existence of a factor with distinct columns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurDoubleSimple.lean) |
| A nonzero word in an opposite pair must occupy at least five positions | [Local ranks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurDoubleSmall.lean), [distance](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurFiveDistance.lean) |
| A nonzero word in the distinct factor can vanish at most twice | [General position and the contradiction $9\le8$](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurFiveSimple.lean) |
| A normalized relation uses at least fourteen ordinary sites | [Induction on the number of columns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurFiveLower.lean) |
| Remove zero terms and normalize the other columns | [Active sites](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurNormalizeProduct.lean), [lower bound with zeros](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurNormalizeLower.lean) |
| Pass from entries of a product identity to observations | [Span of tests](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurEntryModel.lean), [five independent cubic conditions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurEntryCubic.lean) |
| Apply this to matrices | [Block permutations and their signs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignFiveBlocks.lean), [minimum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignFiveLower.lean) |
| Attain the bound | [Matrices](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignFiveConstruction.lean), [polynomial identity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignFivePolynomial.lean), [optimality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SignFiveOptimal.lean) |

In `SchurCode.Entries.lower` the five coordinate sets may be different, even infinite. The cubics belong to the span of products of three coordinate functions. Only the list of ordinary terms needs to be finite. For finite-dimensional rational vector spaces take the coordinates in any bases. The stronger code result `SchurCode.live_lower` needs only a separating observation in each third product power, with no specified global polynomial or coordinate system.

## Verification

The [four-slot bound](..) and the [dimension inequality](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCodeKneser.lean) used here have Lean proofs. The [square calculation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurSquareTarget.lean) and [shortening argument](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurMDSGap.lean) are also formalized. The proof of the five-slot result is independent of the finite calculations.

The dimension proof is a rational specialization of the linear transform method in Mirandola and Zémor. Given a full-support code $A$ and any code $B$, choose $x\in A$ with all entries nonzero such that each coordinate mask $p$ satisfying $pxB\subseteq AB$ stabilizes $AB$. Each bad mask excludes only a proper subspace of choices. Next maximize $\dim T$ subject to $x\in S$, $B\subseteq T$, $ST\subseteq AB$ and $\dim S+\dim T=\dim A+\dim B$. Whenever $yx\in T$, replacing $S$ by the subspace of $s\in S$ with $ys\in T$ and $T$ by $T+yS$ preserves these constraints. Thus $yS\subseteq T$. Taking $y=t/x$ for each $t\in T$ shows $S/x$ stabilizes $T$. Interpolation gives all its level masks, which stabilize $AB$ by choice of $x$. Hence $S/x$ stabilizes $AB$, while $xT\subseteq AB$.

| Step | Lean source |
|---|---|
| Product and dimension | [Model](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCodeModel.lean), [rank transfer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCodeRank.lean) |
| Masks and simultaneous avoidance | [Interpolation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCodeMask.lean), [generic element](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCodeGeneric.lean) |
| Maximization and conclusion | [Transform](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCodeTransform.lean), [lifting](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCodeLift.lean), [bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SchurCodeKneser.lean) |

The [finite checks](check.py) reconstruct the fourteen terms from rational blocks and test all 7,776 entries. They enumerate 16, 80 and 449 multiplicity profiles for 11, 12 and 13 terms, respectively. They check all local incidence patterns on two and three coincident positions, retaining 4 and 82 patterns respectively under the rank and independence conditions. These patterns are necessary local conditions only. The tests include a conic on eight points whose square and cube have dimensions five and seven, a perturbation whose square has dimension six, and a disconnected product of two dimension-three codes with product dimension four and stabilizer dimension two.

The [product audit](../../../../SchurCodeAudit.lean) covers 38 results. The [restriction](../../../../SchurCutAudit.lean), [square](../../../../SchurSquareAudit.lean) and [general position](../../../../SchurMDSAudit.lean) audits cover another 60, 13 and 21. The [pairing](../../../../SchurPairAudit.lean) and [merge](../../../../SchurMergeAudit.lean) audits cover 36 and 33. The [letter](../../../../SchurLetterAudit.lean), [shape](../../../../SchurShapeAudit.lean) and [nine-position](../../../../SchurNineAudit.lean) audits cover 37, 30 and 26. The [circuit](../../../../SchurCircuitAudit.lean), [repetition](../../../../SchurRepeatAudit.lean) and [triple](../../../../SchurTripleAudit.lean) audits cover 31, 21 and 13. The [double](../../../../SchurDoubleAudit.lean), [five-factor](../../../../SchurFiveAudit.lean), [normalization](../../../../SchurNormalizeAudit.lean), [entry](../../../../SchurEntryAudit.lean) and [sign](../../../../SignFiveAudit.lean) audits cover 23, 11, 14, 6 and 15. Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SignFiveOptimal
lake env python3 -B ../../tools/witness-rigidity/replay.py SchurCodeAudit SchurCutAudit SchurSquareAudit SchurMDSAudit SchurPairAudit SchurMergeAudit SchurLetterAudit SchurShapeAudit SchurNineAudit SchurCircuitAudit SchurRepeatAudit SchurTripleAudit SchurDoubleAudit SchurFiveAudit SchurNormalizeAudit SchurEntryAudit SignFiveAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/cubics/five/lines.py
python3 -B ../../tools/witness-rigidity/compatible/priced/cubics/five/merge.py
python3 -B ../../tools/witness-rigidity/compatible/priced/cubics/five/check.py
```
