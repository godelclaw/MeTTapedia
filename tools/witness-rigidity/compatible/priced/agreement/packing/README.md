# Which witnesses must survive a failure?

Suppose each of $k$ departments starts with one distinct root and must obtain $c_i$ additional vertices. Each department grows along directed edges from its root. The final sets must be disjoint. In the full allocation problem the quotas sum to the number of nonroots. Arrows below point away from roots and roots cannot serve as intermediate vertices.

For a nonempty group $J$ of departments, delete any set $D$ of fewer than $|J|$ nonroots. Form $P(J,D)$ from **the deleted vertices together with the nonroots still reachable** from $J$. A deletion tests for a bottleneck. Deleted points count towards the size of its near side. They will be present in the original allocation problem.

**Variable supply theorem.** An allocation exists if

$$
\min_{|D|<|J|}|P(J,D)| \ \ge \ \sum_{i\in J} c_i
$$

for every nonempty $J$. This suffices even for partial allocations with unused vertices. The [Lean proof](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RootPackingPool.lean) counts the starting roots on both sides. Use $u_i=c_i+1$.

## How this strengthens the local condition

[Hajiaghayi, JafariRaviz, Kaviani and Mohammadkhani, Appendix A, Theorem 7](https://arxiv.org/pdf/2608.30945#page=55) use local connectivity. Reverse their arrows, with terminals as sinks in their convention. They require at least the demand of $J$ in vertices connected to $J$ by $|J|$ internally disjoint paths. An immediate neighbor counts automatically and paths may share a root. Each such vertex lies in **every** $P(J,D)$. If the vertex itself is deleted it is counted, and otherwise at least one path remains. Thus the local condition implies the fixed intersection bound, which implies variable supply. Only this elementary direction of the path comparison is needed. The formal comparison in Lean starts at the intersection bound.

The difference is unbounded, already with three roots. Let $a,b$ each point to both gateway vertices. Each gateway has $m$ leaves of its own. Root $c$ points directly to all leaves. Set the nonroot demands to $(1,m+1,m)$. There are $2m+2$ nonroots in total.

* For $J=\{a,b\}$ at most one gateway can be deleted. Both gateways count and at least one full group of $m$ leaves counts. Deleting the other gateway realizes the minimum $m+2$.
* For every particular leaf, deletion of its own gateway excludes it. The intersection has size just two. This also directly rules out two internally disjoint paths from the first two roots to any leaf.
* A group meeting both kinds of roots accounts for every nonroot directly. A single root needs only ordinary reachability.

[The family theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RootPackingGap.lean) verifies the supply condition, the exact intersection size, the gap $m$ and the partition conclusion for every $m$. In witness language a certificate can preserve the count without preserving the identity of the counted objects. This distinction is essential even when the requested final allocation is fixed before the failure tests.

## A theorem for different systems of prerequisites

[RootPacking.System](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RootPackingSystem.lean) gives each root its own family of feasible sets. Every such set contains its root and the singleton is feasible. If $S,T$ are feasible for one root and $T$ has a point outside $S$, some point of $T$ can be added to $S$. This is the one-point extension property of an antimatroid with the root adjoined. Iterating it yields union closure and an order of feasible additions. It includes a rule that requires several prior points together.

Take disjoint feasible prefixes $A_i$ for the roots of $J$, each strictly below its own demand including the root. Other roots cannot lie in the prefixes. Write $B$ for their union and $F$ for the unused nonroots immediately available to any prefix. The following test suffices to attain all requested sizes.

$$
|F|<|J| \quad\Longrightarrow\quad
|B|+|F|\ge\sum_{i\in J}u_i .
$$

[LocalSupply](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RootPackingRegion.lean) allows supersets of $B\cup F$ in the test, equivalently. For directed paths delete $F$. No surviving path from $J$ can leave $B$, proving this test from variable supply.

A separate, quota-independent test asks whether **every** nonempty partial assignment can be extended to cover all remaining points when fewer than $k$ unused points are erased. Roots without an assignment may start or stay unused. [Erasure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RootPackingErasure.lean) proves this is equivalent to having at least $k$ available points whenever some free point is unavailable, including unused roots as available points. One direction erases the entire frontier, the other maximizes the assigned count. [Sizes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RootPackingSizes.lean) shows this suffices for arbitrary positive prescribed counts fitting the ground set. In changing quotas one may redistribute earlier assignments.

## Why the test works

The argument borrows the idea of exposing a small boundary from [Hoyer and Thomas](https://arxiv.org/abs/1605.01474). Here the invariant quantifies over all completions of a family of fixed prefixes. It uses no path orders, distances or numerical ranks of vertices.

1. Fix achieved sizes $t$ and a deficient root $r$. Suppose increasing only its size by one is impossible. Keep two sets $A_i\subseteq K_i$ at each root. At $r$ both are its entire current set. Elsewhere initially $A_i$ is empty and $K_i$ is the singleton root. Every $K_i$ is feasible. It has exactly one more point than $A_i$ except at $r$.
2. Maintain that some packing of sizes $t$ contains the secured sets $K_i$, and **every** such packing uses every point available to an active prefix $A_i$. This holds initially by failed augmentation. Choose a configuration maximizing the total active size.
3. Suppose a point $b$ outside all secured sets is available. It must occur in a completion in some part $i\ne r$. Among all completions choose a largest feasible prefix $S$ extending $K_i$ just before adding $b$ there. Replace $A_i,K_i$ by $S,S\cup\{b\}$.
4. If any new completion leaves a point $a$ available to $S$ unused, then either $S$ is one short of the target or it is smaller. In the first case swap $b$ for $a$, contradicting the old invariant. In the second, both points can be added, and one-point extension fills the part back to its old size using its old vertices. This gives a larger prefix before $b$. Both cases are impossible, so the active size has increased while maintaining the invariant.
5. Therefore all available points are secured. Let $J$ be the roots with nonempty active prefix. The other secured sets are singleton roots. Over $J$ the secured sets have just $|J|-1$ extra points and total size strictly below demand, since $r$ is deficient. This contradicts the test.

The proof is existential. It does not bound the time to find the completion or to check all groups and cuts. In particular it leaves the contraction question in Conjecture A.5 of the cited work open. A circuit lower bound would need to charge the computation of the relevant sets and handle unrestricted reuse.

## Checks

Run `python3 -B check.py`. The control enumerates all directed loopless graphs with three nonroots, no edges into roots, and two or three roots, crossed with all full quota vectors. There are 16,384 and 327,680 instances. The intersection and variable tests coincide here, succeeding on 6,912 and 119,584 instances. Direct allocation finds 9,312 and 180,928 feasible cases, respectively. Neither test is necessary. The seven-vertex separation above uses four nonroots.

On three nonroots there are 35 rooted families satisfying one-point extension. Among all 1,225 ordered pairs and all fitting quotas, the prefix test certifies 9,619 of the 9,751 feasible instances. A control requiring two distinct keys before the last vertex is available has 14 feasible quota pairs with three keys and all 21 with four keys. This joint prerequisite cannot be expressed as ordinary reachability on those same vertices when each key is individually available at the start.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.RootPackingGap
lake env python3 -B ../../tools/witness-rigidity/replay.py RootPackingAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
