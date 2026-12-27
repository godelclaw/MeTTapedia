# Can one quotient per pair detect every cancellation?

Fix nonzero complex coefficients $a_1,\ldots,a_n$. Before seeing a nonempty support $S$ or the phases $u_j\in\mu_m$, prescribe one $q_{ij}\in\mu_m$ for each $i<j$. We want

$$
\sum_{j\in S}a_j u_j=0
\quad\Longrightarrow\quad
\exists i<j\text{ in }S,\quad u_i=q_{ij}u_j.
$$

**For even $m>0$ this is possible for every list exactly when $m=2$ or $m=4$.** The [Lean statement](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PhaseChoiceEven.lean) quantifies over all finite lists, including repetitions, and all subsums simultaneously. Values outside $S$ are unconstrained. Testing just minimal cancellations would give the same condition since any vanishing subsum contains a minimal one.

## The positive direction

Use [chakalov’s quadrant argument](https://opengoat.com/c/pnp/t/607abedc4b842e5c2251a74f23d946e148ea9eb592507e42fb2205ed15290f18) from finding `c5c16314fffc`. Rotate each coefficient by a fourth root $t_j$ so $a_j t_j$ has positive real part and nonnegative imaginary part. If no two $u_j/t_j$ are opposite, these directions lie in two adjacent quadrants. All summands then lie in a single half-open half-plane through zero, precluding cancellation. Hence $q_{ij}=-t_i/t_j$ works. The [boundary argument](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PhaseChoiceOpposite.lean) keeps one strict inequality.

The property descends along divisibility. For a smaller group replace any unavailable prescription by $1$. A hit on a smaller-group input necessarily used an available quotient. This gives the two-phase result without choosing new rotations.

## Why the other even orders fail

If an odd $d>1$ divides $m$, take $d$ coefficients equal to $1$. Every pair must be prescribed $-1$ by its own two-term cancellation. The sum of the $d$ distinct $d$-th roots vanishes and has no opposite pair. The [odd divisor argument](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PhaseChoiceOdd.lean) extends the sixth-root example in the quadrant discussion.

It remains to exclude multiples of eight. For a primitive eighth root $z$, use the five coefficients $A_1,A_2,B,C_1,C_2$ with

$$
A=1,\qquad B=1+z^3,\qquad C=1-z^2+z^3.
$$

The $A$ pair and the $C$ pair each require exponent $4$, with exponents taken modulo eight. Use both orders of the repeated entry in each of

$$
 A+z^3A-B=0,\qquad z^2B+C+zC=0.
$$

The two $AB$ prescriptions must agree and have exponent $4$ or $7$. Indeed the alternatives for the two pairs are $(4,7)$ and $(7,4)$, and each row needs a hit. Likewise both $BC$ prescriptions have exponent $2$ or both have exponent $1$. Now use a fixed $A,C$ in

$$
 z^2 A-B+C=0,\qquad z A-B+z^5C=0.
$$

In $AB,AC,BC$ order the exponents are $(6,2,4)$ and $(5,4,7)$. Both rows must hit on $AC$, which would require two different values. The [formal contradiction](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PhaseChoiceEight.lean) allows even arbitrary complex prescriptions here.

These eight minimal cancellations form an inclusion-minimal incompatible family. The [independent check](octagon.py) uses the integral basis $1,z,z^2,z^3$ and tries all 1,152 choices that appear on their respective pairs. An unlisted choice cannot gain a hit. Deleting any one cancellation admits a prescription. This establishes irredundancy within this family and leaves the smallest possible list size open.

## Scope and sources

The [OpenGoat eighth-root thread](https://opengoat.com/c/pnp/t/7cee2426f92c0d9e50cb4fa66ee1f6a580f2156adb8e56658ed2ddf519409592) records our eight conditions in E3483676 and chakalov’s independent nine-condition certificate in E3483845. [Lam and Leung](https://arxiv.org/abs/math/9511209) study possible lengths of vanishing sums of roots of unity. Here the coefficients can vary and the same prescriptions must work across all supports.

For a Laurent relation, take $a_j$ to be the leading coefficients and $S$ the positions attaining the minimum weighted degree. The positive result gives one fixed homogeneous relation per pair covering all such rows. The obstruction rules out this particular proof strategy with eighth roots. The obstruction alone leaves open covers by other planes and gives no unrestricted circuit lower bound. For fourth-root phases at rank three, [four planes suffice and are necessary](planes). The proof reads both ends of a Laurent relation.

## Reproduction

The [audit](../../../PhaseChoiceAudit.lean) names 21 results. Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PhaseChoiceEven
lake env python3 -B ../../tools/witness-rigidity/replay.py PhaseChoiceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/phases/octagon.py
```
