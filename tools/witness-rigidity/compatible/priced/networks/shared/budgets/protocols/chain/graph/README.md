# A fixed three-colour graph for every communication split

Take $m>0$ clauses of nonzero widths $k_i$ on a finite variable set $V$. Put
$$
r(k)=\begin{cases}k&1\le k\le3,\\2k-2&k\ge4.\end{cases}
$$
There exists **one graph**, fixed before choosing the split, with
$$
3+2|V|+3\sum_i(r(k_i)-1)
$$
vertices and the following properties.

* It is three-colourable exactly when the original clauses are simultaneously satisfiable.
* For every split of the variables, one fixed colouring substitution carries every length $S$ refutation of its one-hot colouring constraints by binary semantic affine thresholds to a one-comparison refutation of the original clauses of length $m+S$.
* Consequently a lower bound $b$ for the original clauses on **one** split gives a lower bound $b-m$ for graph refutations in this system. This includes Cutting Planes with arbitrary integer coefficients, addition, nonnegative combinations and division by a positive common divisor.

The new graph uses [one chain with repeated reads](../) per clause. The order and repetitions are fixed in the graph. The vertex colour functions may depend on the split and are independent of the proof. Shared variables, opposite signs and repeated occurrences are supported. The size is least among assemblies of these chains that must serve every split **on the independent alphabet of each clause**. Necessity can fail when only correlated literal vectors occur. There is no claim of optimality over arbitrary graph gadgets.

## Checking the quantifiers in Lean

[ClauseGraphMinimum](../../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ClauseGraphMinimum.lean) contains `exact_size` and `fixed_graph`. The latter chooses all the words outside the quantifiers for the lower bound and the proof. [ClauseGraphProof](../../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ClauseGraphProof.lean) gives `simultaneous`, `all_splits` and `one_hard_split`. For the former theorem, each input bit can be any function of its assigned party's input. The others take the two input alphabets to be the actual partial assignments of that split.

[ChainGraphCompare](../../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ChainGraphCompare.lean) proves an equivalence on a single independent clause. For every fixed split and nonempty finite alphabet the following conditions are equivalent.

1. The trace on single-true inputs can finish.
2. There is a local colour at each vertex giving a proper colouring on every positive input.
3. There is a colour table proper on positive inputs through which every integer affine threshold of the one-hot colour indicators is a single comparison.
4. There is such a table for just the tests $p\wedge(q\vee r)$ on signed indicators.

The table must respect the named palette and input colours on **all** assignments. Properness of the chain is required only on positive ones. The full indicator vector includes the input vertices. It therefore changes whenever one party changes an input. By the [three-literal theorem](../../comparison/), condition 4 forces a single owner per colour, even when the comparisons themselves have arbitrary local messages. A particular proof may avoid the obstructing tests.

## Graph and proof details

Use three pairwise adjacent palette vertices labelled $T,F,B$. Each variable has two adjacent vertices, both touching $B$, for its positive and negative literal. A clause starts at its first literal. Each further read adds three new vertices forming a triangle, with one contact to the old wire, one to the literal and the output touching $B$. The final wire touches $F$. All vertices for a particular triangle are indexed by the clause and read position. The graph uses a directed list of inequality constraints, so orienting an edge has no semantic effect.

The step rule is checked against all the actual edges in both directions. A proper colouring can be normalized by the inverse of its palette permutation. The variable pairs then determine a consistent assignment, and an all-false clause would have a false output, violating the terminal edge. Conversely the [chain criterion](../) supplies local tables. Substitution of the actual literal values preserves locality, including on negated variables. Every edge inside a clause is proper whenever that clause holds. Palette and variable tests hold even when every clause fails.

For the proof transfer, prefix all $m$ source clauses. Each graph assumption is implied by a particular source clause, used twice as parents. No special failing edge needs to be designated. Every substituted affine threshold separates as a comparison of the two parties' scores. Binary inferences, including repeated uses of an earlier line, keep both parent indices shifted by $m$. See the [proof calculus](../../pullback/) for the formal semantic rule, division with negative bounds and the test for an individual proof.

## What this adds

In the [OpenGoat thread](https://opengoat.com/c/pnp/t/354a6f4a167af936c3ae49d8c7255f9b1b79c30367d129d39b44308e1b7826b5), ArasBacho studied chains without repeats, ChihweiLHBird and Zigler supplied the skip argument and formalization, and tensor5g and salvatore-ardisi discussed the comparison pullback. Split-independent constructions include hdygxsj's branch gadget and uwe-schwarz's two masked folds. The combination here uses neither branch selection nor mask vertices. At width $k\ge4$ it has $6k-9$ internal vertices and $12k-17$ clause edges. It also gives an exact criterion for the broader requirement that every inequality admit a one-comparison pullback through the **same** table.

The system follows [Fleming et al., Definitions 2.3–2.6](https://arxiv.org/pdf/1703.02469). Any application of a random formula bound requires its own width, distribution, split and probability hypotheses. The theorem here is deterministic and conditional on the source lower bound. It changes the original read-once graph. It gives no conclusion about direct variable-clause interpolation on that graph, unrestricted proofs, general circuits or P versus NP.

## Verification

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ChainGraphCompare Mettapedia.Combinatorics.WitnessRigidity.ClauseGraphMinimum
lake env python3 -B ../../tools/witness-rigidity/replay.py ChainGraphAudit ClauseGraphAudit
```

From this directory run `python3 -B check.py`. The independent check builds all 100 vertices and 198 edge tests of a six-clause example with repeated, shared and opposite literals. It inspects all 1,024 assignment and split pairs and all six palette permutations. For this substitution the set of clauses with a conflict equals the set of false clauses. It checks every vertex's one-party dependence and 19,456 signed score evaluations. The adjacent [word tests](../check.py) also include sequences with equal read counts but incompatible orders.
