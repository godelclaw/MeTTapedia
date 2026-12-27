# More row distinctions per unit of rank

**Theorem.** For every $1\le x<(3/2)^{57/92}$ and every sufficiently large $n$, there exists a simple graph with a cut of sizes $\lfloor n/2\rfloor,\lceil n/2\rceil$ for which the proper three-colouring compatibility matrix satisfies

$$
0<r_K,\qquad D\ge x^n r_K
$$

over every field $K$ simultaneously. Here $D$ counts distinct nonzero rows and $r_K$ is ordinary matrix rank. In particular $x=1.28558$ works. The right side of the cut has internal edges. See the [matrix definition](../) and [Lean statement](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileLiftExplicit.lean).

The [OpenGoat question](https://opengoat.com/c/pnp/t/6c6d1779a01cdee1298eacb0652e41758447cdd13517201a4f23ebd21b29aa0f) asks for the exact maximum. It remains open. Finn-Fengming's finding E3446068 points to varying degrees in a fully subdivided graph and gives the target exponent $8/13$. We instead vary the distances between degree-three vertices, leaving some edges undivided. The proof below passes $8/13$ with maximum right degree three and works deterministically. It does not need a typical-case assertion for a random graph.

## The local criterion

Fix a finite base on $d$ vertices with $2e$ incident labels. Each of three labels specifies an involution. Its fixed points indicate missing edges. Write $uv$ for the directed edge from $u$ to $v$ with its label understood. A child of $uv$ leaves $v$ by a different present label. For weights $w$, let $S_w(uv)$ sum $w$ over these children. Require two positive vectors $p,q$, scaled so that every weight is at least one.

* **Growth.** $S_p(uv)\le a p_{uv}$ with $0\le a<3/2$.
* **Contraction.** With $0\le\gamma<1$, require $S_q(uv)\le\gamma q_{uv}$ or a unique child $vz$ satisfying $S_q(vz)\le3\gamma q_{uv}$.

Choose $B\ge1$ large enough that the sum of outgoing $p$ at each vertex is at most $aB$. Choose $C\ge0$ bounding $q$ above. The resulting achievable rates are all $1\le x<(3/2)^{e/(2d)}$ for $d>0$. [The supply theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileLiftSupply.lean) only needs checks on the base.

### Why use two weights?

A walk transports a forced choice in a two-element list. A single forward neighbour still contributes an entire walk. For colour counts, the same step followed by another comparison can reduce sensitivity by a factor of three. The two tests measure different effects of the same degree-two vertices.

Lift the base to pairs consisting of a vertex and an element of a finite set carrying three involutions with no short reduced relation. Use the same label on both coordinates. Distinct present labels give distinct neighbours. A return without immediate reversal would give a short reduced relation in the second coordinate. The lifted graph is simple, has arbitrarily large girth, and retains both tests exactly. The [construction by reduced words](../) supplies such involutions. Taking tagged copies permits every positive multiple of a fixed fibre size.

Write $h$ for the fibre size. Put the lifted graph with $N=dh$ vertices and $E=eh$ edges on the right, with a different private leaf on the left at every vertex.

### How many rows?

A length-$m$ walk has $m$ edges. At most $a^m B$ walks without immediate reversal start at a given site. Induct with the incoming weight after the first step. To count walks **through** the site, split at one of its $m+1$ possible positions and reverse the first piece. Ignoring the join restriction only increases the count, giving at most

$$
(m+1)a^m B^2 .
$$

At girth at least $m+2$ all these walks have distinct vertices. Each left word forbids one colour at each right vertex. Among all words, at most a fraction $3(2/3)^{m+1}$ can propagate a forced choice along any fixed walk. The [list counting lemma](../#many-lists-are-full) now applies. For $0<\rho<1$ choose $m$ with

$$
2B^2(m+1)\left(\frac{2a}{3\rho}\right)^m\le1-\rho .
$$

At least $(3\rho)^N$ words avoid all such propagations. If a literal forced its opposite, remove immediate reversals in an implication path. Any remaining short closed path violates the girth condition, and a long one contains a forbidden segment. Hence every listed colour extends separately. The coordinate projections recover the entire word, so $D\ge(3\rho)^N$. See the [walk incidence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BranchCountIncidence.lean) and [extension](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BranchCountLists.lean) proofs.

### How much rank?

The number of proper right colourings bounds rank over every field. At girth at least $2k+2$ the [local comparison argument](../mixing) gives

$$
r_K \le 3^N \left(\tfrac23(1+2C\gamma^k)\right)^E .
$$

Combining gives a ratio at least $\big[\rho^d(\tfrac32/(1+2C\gamma^k))^e\big]^h$. The walk test permits $\rho$ arbitrarily close to one since $2a/3<1$. Choose $\rho$ near one and $k$ large enough to beat $x^{2d}$ strictly inside the brackets. A fixed sufficiently large girth now suffices. Repeat complete blocks, padding both sides with isolated vertices to achieve the requested size. The unused remainder is bounded independently of $n$, so the strict slack absorbs it. [BranchCountSeparation](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/BranchCountSeparation.lean) proves this last step.

## The two certificates

Use three perfect matchings between two sets of $t$ vertices numbered from zero. The first is the identity. The other two permutations give the destinations in order. At the source use labels $0,1,2$ respectively. At destinations below $b$ replace label $i$ by $-i\bmod 3$. Elsewhere replace it by $i+1\bmod 3$. Subdivide exactly once wherever labels disagree, using the designated label at each end.

| $t$ | $b$ | Second matching | Third matching | $d$ | $e$ |
|---:|---:|---|---|---:|---:|
| 5 | 4 | 1 4 0 2 3 | 4 0 3 1 2 | 21 | 26 |
| 11 | 9 | 9 10 3 5 6 0 8 1 7 4 2 | 7 6 0 10 2 3 4 9 1 5 8 | 46 | 57 |

The vectors are stored with the incoming label at the arrival vertex in the [21-vertex](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileLiftExample21.lean) and [46-vertex](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ProfileLiftExample46.lean) files. To find candidate weights, let $M$ sum children for the first test. For the second, use one third the sum of grandchildren at single-child steps, and the sum of children elsewhere. Solve $(I-M/\lambda)w=\mathbf1$ numerically at $\lambda=3/2,1$ respectively, then round $4w$ down. The proof uses only integer inequalities on the stored data.

| Base | Largest growth quotient | Largest contraction quotient |
|---|---:|---:|
| 21 | $1071/715$ | $167/171$ |
| 46 | $21031/14024$ | $189/193$ |

Both pass with $a=14999/10000$, $B=50000$, $\gamma=99/100$, $C=200$. The [independent check](lifts.py) reconstructs the graphs, forgets labels and recomputes all quotients. It rejects unit weights in either test and a broken involution. On the larger example it checks the finite inequalities at $\rho=999999/1000000$, $m=2000000$, $k=4000$ for the explicit rate. These radii give an existence proof. The actual lift by permutations would be enormous.

## Verification

The [walk audit](../../../../BranchCountAudit.lean) lists 30 results and the [lift audit](../../../../ProfileLiftAudit.lean) lists 34. Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ProfileLiftExplicit
lake env python3 -B ../../tools/witness-rigidity/replay.py BranchCountAudit ProfileLiftAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/lifts/lifts.py
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles.py
```

Across all four-vertex graphs, all lists and walk lengths one through four, the extension check tests 20,736 cases. All 6,891 cases with simple walks only and no propagation pass. Dropping repeated-vertex walks without a girth condition gives 2,115 false positives. A triangle with identical lists of size two already fails if one looks only for simple walks of three edges.

The [separate finite census](../../profiles.py) also reproduces Finn-Fengming's example on 24 vertices. The right graph is a 12-cycle with chords $(0,4),(2,7),(5,9),(8,11)$. Two enumerations give 235,467 distinct nonempty rows. Of these, 49,254 arise from full lists. Binary rank and the number of proper right colourings both equal 852. The exponential theorem concerns representation at a specified cut. It does not supply a lower bound for unrestricted Boolean circuits.
