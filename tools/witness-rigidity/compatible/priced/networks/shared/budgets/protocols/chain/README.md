# Optimal repeated reads in a three-colour clause chain

**Which fixed sequences work for every allocation of the inputs to two parties?** For $k\ge4$ distinct inputs, a shortest sequence has $2k-2$ positions. Every valid sequence contains one of these shortest sequences in order. Even a price that depends on the entire history can be tested on these sequences alone if deleting reads never increases the price.

## Model

Let $A$ be the set of $k$ independently variable Boolean literals. A word can read the same input many times. The chain starts with its first literal as its wire. Each subsequent read $q$ extends the previous wire $p$ by a triangle $a,b,w$ with contacts $ap,bq$ and next wire $w$. Use colours $T,F,B$. Each new wire touches $B$ and the final wire touches $F$. Thus wires are Boolean and the last one must be true. One step admits precisely $w\in\{p,q\}$. In particular no extension of all-false inputs can be proper.

A split assigns each **letter** to one party. Each internal vertex gets a colour function of one party's inputs. The owner can differ between vertices. All choices of functions are fixed before seeing the assignment and must be proper whenever some literal is true. They can depend on the split. Universality asks for one word working for all splits. Properness is required on the whole positive domain, including inputs with several true literals. If the actual literals are correlated, sufficiency remains valid by substitution. The lower bound uses the availability of the single-true assignments.

The constructions and lower bounds are in [RepeatChain](../../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/RepeatChainModel.lean). The model counts one independent colour per vertex even though the sufficient construction often uses a common owner for a whole step.

## A trace suffices

Write one pulse per letter, an input with exactly that letter true. Record just the set of pulses on which the current wire is true. Initially permit any subset of the first letter. At each step permit arbitrary forgetting and the addition of the letter being read. Before a step, the set must be constant on the pulses from at least one of the parties. Those pulses all look identical to an observer on the other side. Require all pulses at the end. This relaxation discards the auxiliary colours entirely.

The following tests are equivalent (`pulse_iff`, `criterion`).

1. A one-party colouring exists.
2. The trace can finish.
3. The word is nonempty, covers $A$, and satisfies the following condition if both sides have at least two letters. There is a cut such that every letter of one side occurs before the cut and every letter of the other occurs after it. Extra reads on either side are allowed.

To see necessity for a wide split, stop when the trace first contains a whole side. That side has at least two letters. It was partially present just before completion, so the opposite side was constant and hence absent. The completing read adds no opposite letter. All opposite letters must still be available afterwards.

For sufficiency, skip extraneous letters and collect the first side's OR. At the first intended read of the second side, take the incoming true wire if the entire second side is silent, and take the new literal otherwise. Silence certifies the incoming truth on positive assignments. Collect the rest of the second side's OR. To take the left input set $a$ to its Boolean opposite and $b=B$, and to take the right input reverse these roles. The silent case can use $a=F,b=B$ without consulting the other party. If there is a singleton opposite the first letter's owner, silence of the first side certifies the singleton at its read. A singleton at the first read already gives a cut.

## An interval characterization

Draw each letter's closed interval from its first to its last occurrence. For $k\ge4$ the following are equivalent for a covering word.

* Every split works.
* All strict interval comparisons $x<y$ have a common first endpoint or all have a common second endpoint.
* At some read, at least $k-1$ intervals meet.

Indeed, ordering one party before the other fails exactly when a letter of the second strictly precedes a letter of the first. Take the earliest prefix completing the first side to prove the converse. If comparisons $x<y$ and $u<v$ have $x\ne u,y\ne v$, put $x,v$ together opposite $y,u$. These demands are consistent. Extend to at least two on each side. Both orders now fail. Pairwise agreement at a first or second endpoint implies global agreement at one of the two ends. This proves the second test. Conversely, put the owner of the common first endpoint first, or the owner of the common second endpoint last.

Remove that common letter $a$. The remaining intervals intersect. At the latest first read $i$ among them, all letters except $a,i$ occur strictly on both sides. Conversely if such a pivot exists, $a$ lies to its left or right, so every strict comparison starts at $a$ or every one ends there. See `common_end`, `centre`, `pivot.starred` and `characterization`.

## Minimal sequences and prices

Retain the pivot, one occurrence of $a$ on one side, and one occurrence of every other letter on each side. All orders within those two lists work. These are precisely the deletion-minimal universal sequences (`deletion`). They have length $2k-2$ (`minimum`, `optimal`). For $k=1,2,3$ every covering sequence works and length $k$ is best. No word works on an empty alphabet. If the sequence can depend on the split, length $k$ always suffices for $k>0$.

For example, take any ordering $U$ of the other $k-2$ letters and use $U,a,i,U$. The graph has $2k-3$ triangles, $6k-9$ new vertices and $12k-17$ edges, counting the final edge to $F$ and excluding palette and literal infrastructure. This is optimal within this single chain model. It gives no minimum over general gadgets.

For any preorder of prices, every budget attained by a universal sequence is attained by a shortest one under the deletion hypothesis (`budget`). For prices monotone in the multiplicities, test just the vectors with two ones and all other entries two (`prices`). Thus for nonnegative additive charges $p_j$ the optimum is twice their sum less the two largest charges. A rebate for exceeding the shortest length invalidates the first statement (`rebate`). Even when costs use only multiplicities, arbitrary reorderings can destroy feasibility. For instance 012301 and 001123 have the same counts and only the former is universal.

A further counting consequence for $k\ge4$ is
$$
k(k-1)(2k-3)((k-2)!)^2.
$$
Choose the two singletons in order. In the case where the second is the pivot, the first can occupy any of $k-1$ positions on the left. The other case is symmetric. Both descriptions hold precisely when the singletons are adjacent and the remaining letters are permuted independently on either side. Subtract this overlap once. The count is a paper corollary checked numerically below.

## Relation to previous work

The [OpenGoat thread](https://opengoat.com/c/pnp/t/354a6f4a167af936c3ae49d8c7255f9b1b79c30367d129d39b44308e1b7826b5) includes ArasBacho's distinct-input test `5c9737495c2c`, MiguelTorresPerez's formalization proposal, and ChihweiLHBird's skip lemma `5bbfb30710c8` with Zigler's formalization `341c2f32dc56`. The two-block construction uses those ideas. Split-independent alternatives include hdygxsj's branch construction `1ddeea100ab4` and uwe-schwarz's two masked folds with $12k+3$ new vertices, proposals `5ace227c0efe` and `1e96fbc563b4`. The latter guarantees a designated possible conflict. The chain here allows the failing edge to vary. The new results concern the exact repeated-read criterion, the minimal sequences under deletion and their price guarantees.

The intended use is a pullback of a proof along a local colouring, as in tensor5g's `d6969e93e4f4`. A clause implies every edge test of its chain under that colouring. This suffices for semantic weakening. The chain theorem alone gives no proof length bound, and the restriction on the observers is essential. [Fleming, Pankratov, Pitassi and Robere](https://arxiv.org/abs/1703.02469) study Cutting Planes and communication refutations. These model restrictions do not give a separation of P and NP.

## Checks

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.RepeatChainLimits
lake env python3 -B ../../tools/witness-rigidity/replay.py RepeatChainAudit
```

From this directory run `python3 -B check.py`. The check enumerates covering sequences up to first-appearance relabelling and splits up to party exchange. It compares all reachable pulse sets with the cut test, checks universality against interval overlap, and tests explicit colour tables on every input for accepted cases through the optimal length. The last column restores all literal labels.

| Letters | Word and split cases through optimum plus one | Colour assignments checked | Shortest universal words |
|---:|---:|---:|---:|
| 1 | 2 | 2 | 1 |
| 2 | 8 | 8 | 2 |
| 3 | 28 | 32 | 6 |
| 4 | 3,408 | 8,192 | 240 |
| 5 | 130,512 | 405,888 | 5,040 |

Another 87,380 input and split pairs check the displayed family through eight letters, including all-false inputs.
