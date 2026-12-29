# Repeated probes and exchanges on a matching

When can a shared read prevent the exchange of two pieces of computation? This note studies independent sets, with a bit at each vertex. Given two partial transcripts, **every** completion consistent with both must be legal whenever each transcript occurs in the selected family. The data distribution can be supported entirely on independent sets. Soundness still applies to completions outside that support.

## Paying for empty edges

Let $m$ be the input distribution, $w(x)\le m(x)$ a nonnegative selection of total mass $\delta$, and $A_x,B_x$ two deterministic transcripts on input $x$. A transcript specifies an assignment on its read set. Every completion reproduces it. Use the [cubic inequality](../../circuits/splice/README.md) with a relation containing all selected pairs and with joint price $C$. Thus the selected mass of each pair is at most $C$ times the product of its marginal probabilities under the two separate readers. The relation may be the set of selected pairs itself.

Fix an anchor $x$ of positive selected weight. Take $h$ disjoint edges $(u_j,v_j)$ whose endpoints both have value zero at $x$. The first reader probes $u_j$ and the second probes $v_j$. The edges may depend on $x$. Assume each tested edge, conditional on its exterior, has probabilities proportional to $(1-t,t,t,0)$ in the order $00,10,01,11$, for $0\le t<1$.

For **each pair in the relation**, assume the readers share at most $r$ of the $u_j$ and at most $r$ of the $v_j$. Require a completion of this pair making every tested edge with a shared endpoint empty. Under these assumptions for every anchor,

$$
\delta^3(1+t)^h(1-t)^{2r}\le C^2 .
$$

At $r=0$ this gives the disjoint matching inequality. For small $t$, each additional shared position costs about two tests at this step. There is a separate price for ensuring shared edges can be made empty.

### Proof

A partner $y$ of $x$ has both crossed pairs $(A_y,B_x)$ and $(A_x,B_y)$ in the relation. Mark every tested edge where $A_y$ reads $v_j$ or $B_y$ reads $u_j$. There are at most $2r$ marked edges by applying the overlap bound to these two pairs.

On a marked edge, every observed value of $y$ is zero. For example, if $A_y$ reads $v_j$, its cross with $B_x$ has a shared endpoint there, so all of its answers on this edge are zero. Any reading of $v_j$ by $B_y$ has to agree. Any reading of $u_j$ by $B_y$ agrees with $A_x$ by the opposite cross. The symmetric argument covers marks from $B_y$.

Enlarge each partner pair to its entire transcript cylinder, retaining the original relation for the two crosses. The marks stay fixed. Require both bits to be zero on each marked edge. One zero is already known, so a fraction at least $(1-t)^{2r}$ of the cylinder mass remains. This fraction applies to the **whole cylinder**. Within the selected family alone it can be zero. The cylinders for different transcript pairs are disjoint.

Two surviving words $y,z$ agreeing off the matching and having the same occupied edges must be identical. Mix $A_y$ with $B_z$. A common probe on a tested edge makes the edge marked in at least one of the two words, hence empty in both. All other common probes agree by the exterior assumption. The mixture is therefore compatible. If $y$ occupies $u_j$ and $z$ occupies $v_j$, the edge is unmarked in both words. Neither transcript blocks either endpoint. Turning both on contradicts soundness. The reverse mixture rules out the opposite disagreement.

Orient every occupied edge to the right, preserving mass by the symmetry of the two nonzero orientations. The preceding uniqueness makes this map injective. Its image has all left endpoints zero, of probability $(1+t)^{-h}$. The original partner mass is therefore at most $(1-t)^{-2r}(1+t)^{-h}$. Applying the cubic inequality proves the claim.

### Verification

[PercentPin](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPin.lean) proves the extension price. [PercentMarks](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentMarks.lean) proves the bound for the marked set and the forced zeros. [PercentClean](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentClean.lean) proves the full-cylinder inequality. [PercentExchange](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentExchange.lean) proves splice compatibility and uniqueness from the exterior and occupancy indicators. [PercentDensity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentDensity.lean) sums over transcript pairs and bounds the image mass. [PercentPartners](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PercentPartners.lean) gives the theorem in `PercentRead.density`.

Run from the Lean project.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PercentPartners
lake env python3 -B ../../tools/witness-rigidity/replay.py PercentPartnersAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/percent/partners.py
~~~

The control checks 4,225 pairs of decision trees of depth at most two on one edge and two control bits, using one fixed orientation of the split. It examines 1,040 anchor cylinders, 5,776 partner cylinders and 1,740 comparisons with equal exterior and occupancy. In 256 cases requiring empty marked edges discards some of the enlarged cylinder. Separate examples check why the enlargement and off-support soundness matter.
