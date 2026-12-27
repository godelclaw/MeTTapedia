# A limit on signed rectangle proofs for the six-vertex clause lift

Use the [same clause search](..) on the complete bipartite graph $K_{3,3}$ at any odd charge. Call a real score normalized if its sum on **every** rectangle admitting a single legal answer is at most one. Even a score assigning a separate arbitrary real number to each of the $2^{27}$ input pairs satisfies

$$
\sum_{x,y} s(x,y) \le \frac{18368}{9} < 2048.
$$

Thus this method alone cannot exclude depth eleven. The [OpenGoat question](https://opengoat.com/c/pnp/t/21c4b855943c8f655117f33131208f304911043140f6c5423fec5a46b6d93240) has an upper bound of twelve from ChihweiLHBird's balanced protocol. The exact depth still needs an argument about actual protocols. The obstruction also applies to the weaker output requiring just a violated vertex, since every clause rectangle is legal for that search too.

## Reduction to 352 variables

Write Bob's pair of strings as $(b,b\oplus t)$, Alice's string as $x$, and the selected bits as $z=b\oplus(x\land t)$. The violation set is $T=h\oplus\partial z$ with $h$ the odd charge. Flipping both input bits on edges of any prescribed boundary transports between charges differing by that boundary. Connectivity thus lets us take $h=\{0\}$.

Averaging a score over the following permutations preserves both its total and normalization. Each is a product of an Alice permutation and a Bob permutation, carrying each output rectangle to another such rectangle.

* Translate selectors by a fixed mask and swap Bob's two bits on exactly the corresponding edges. This fixes $z$.
* Flip both Bob bits on an even subgraph. This fixes $T$.

Together these actions are transitive at fixed $(t,T)$. A selector translation can align the rows, after which the difference of the selected strings has zero boundary. Finally average over all 72 graph automorphisms, following each relabelling by the edge flips needed to restore the charge. The induced action on $(t,T)$ is just relabelling. This leaves 352 orbits. Let $u_i$ be the resulting score and $m_i$ the orbit size in slope and syndrome space. Each $(t,T)$ has $512\cdot16=8192$ input pairs since the boundary has rank five. The total is $8192\sum m_i u_i$.

## Seven tests suffice

Order the edges lexicographically from $0,1,2$ to $3,4,5$, first edge in the low bit. Fix the label at vertex zero with selectors and selected values all zero. For any row set below, **any** subset of columns with zero first bits on the star forms a legal rectangle. Use the binary span of the stated generators on the remaining six selector bits.

| Generators | Row count | Price |
|---|---:|---:|
| 1, 16 | 4 | 32760 |
| 1, 2, 8 | 8 | 23520 |
| 1, 2, 24 | 8 | 23100 |
| 1, 2, 32 | 8 | 42000 |
| 1, 6, 48 | 8 | 13020 |
| 1, 8, 18 | 8 | 9450 |
| 1, 8, 18, 36 | 16 | 6825 |

For fixed slope the remaining first bits give 16 initial violation sets $a$ containing zero, each four times. For each $(t,a)$, count the orbit indices of $(t,a\oplus\partial(x\land t))$ over the rows. Divide the resulting nonnegative count vector by the gcd of its entries, calling the primitive vector $f$. Add the gcd to $c_{rf}$ for this row set $r$. There are 1,961 such vectors. The four physical copies imply

$$
4\sum_f c_{rf} [f\cdot u]_+ \le 1
$$

for every row set, by keeping all columns with positive subtotal.

The [integer certificate](column-weights.txt) supplies numbers $a_f$ in lexicographic order of the sorted index lists with repetitions. For the seven prices $p_r$ above it verifies

$$
0\le a_f\le\sum_r p_r c_{rf},\qquad
\sum_f a_f f = 151200\,m.
$$

Only 845 coefficients are positive. Multiply the identity by $u$, replace each subtotal by its positive part and use the seven inequalities. This gives $151200\,m\cdot u\le \sum_r p_r/4=150675/4$. Multiplying by $8192/151200$ gives the stated bound. This uses the fractional relaxation underlying [Jain and Klauck's partition bound](https://arxiv.org/abs/0910.4266). A linear program suggested the certificate. Every check uses exact arithmetic.

## Verification boundary

* [The graph check](check.py) constructs all 352 orbits, counts the columns from the seven bases, verifies the two certificate conditions and regenerates every byte of the Lean tables. It also checks that a deletion, an imbalance and an excessive coefficient are rejected.
* In [Lean](../../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity), `FractionalSearch.ceiling` proves the general implication for any finite board with a symmetry and legal column selections. `ProfileTiling.certificate` verifies the 845 active profiles, all seven multiplicities for each and the 352 balance equations. Physical multiplicities and coefficients both include the factor four. `ProfileTiling.bound` rules out 2048 for **all** real solutions to the seven tests. `ProfileTiling.transfer` states the sufficient board hypotheses explicitly.
* The identification of the graph with these tables uses the argument above and the independent graph check. The Lean transfer theorem takes that identification as a hypothesis. No depth lower bound for this graph follows from the certificate.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ProfileTilingBound
lake env python3 -B ../../tools/witness-rigidity/replay.py FractionalSearchAudit ProfileTilingAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/budgets/protocols/search/fractional/check.py
```
