# Finding a certificate can cost more than reading one

Take three blocks of $d$ bits each, $d\ge 1$. Each block votes yes when its number of ones is even. A certificate names two blocks that agree. The task is to output **only the two indices**, with no requirement to give the vote.

| Task | Exact cost |
|---|---:|
| Confirm a given valid pair by reading input bits | $2d$ |
| Shortest certificate of the majority on every input | $2d$ |
| Find any agreeing pair, worst case | $3d$ |
| Find any agreeing pair, average on either parity class | $5d/2$ |
| Decide the majority, same two measures | $3d$ and $5d/2$ |

The cost is the number of distinct input positions inspected. The worst-case upper bound also counts reads with repetitions. The averages use uniform inputs conditional on odd or even total parity. The procedure must be correct on **all** inputs, even when evaluating one of these averages. Reading a given pair costs two complete blocks because changing one unread bit in either block reverses agreement.

## When changing the output costs no additional reads

A partial assignment defines a cylinder of possible inputs. Call a task ready there if some one output works throughout the cylinder. Outputs can be drawn from any set and there can be many correct ones.

Suppose a source task has a correct decision tree and the target output type is inhabited. The following conditions are equivalent.

* Every cylinder where the source is ready also makes the target ready.
* Every correct source tree can solve the target by relabeling its leaves, preserving all queries and branches.

For the converse, query the defining positions of a cylinder first. On a match, stop at its common answer. On a mismatch, use the given source tree. Any successful relabeling supplies a common target answer on the match branch. This characterizes a transfer of query cost. It puts no efficiency bound on computing the new labels.

For parity blocks, every incompletely read block can still vote either way, independently of the others. So a cylinder decides the majority exactly when it fixes two agreeing votes. It guarantees a particular agreeing pair under exactly the same condition. This proves transfer in both directions. The parity block lemma works for **any** relation on a finite set of votes.

## Paying for the difference between two populations

Consider two probability laws on finite sets of worlds. Each reports $k$ coordinates with arbitrary alphabets. Suppose deleting any one coordinate makes the two reports identically distributed. Write $D$ for the left acceptance probability minus the right one and $\delta$ for total variation of the report laws. Cancel common mass before counting. Call a coordinate necessary at an accepted left report if some rejected right report agrees everywhere else. This is equivalent to membership in every certificate of acceptance against the right population.

For each coordinate separately, at least $D$ residual left mass needs that coordinate. Couple the residual laws after deleting it. An accepted left report paired to a rejected right report must need the deleted coordinate. Summing proves

$$
 kD\le \int \#\{\text{necessary positions}\}\,d\text{(left residual)}.
$$

Suppose accepted left reports have certificates of size at most $r$ and rejected right reports have certificates of size at most $s$, each against the opposite population. The two inequalities together give

$$
 [k(r+s)-rs]D\le rs\delta,\qquad
 (2k-r)D\le r\delta\quad\text{when }s=r.
$$

The block example attains the latter bound with $k=3d$, $r=2d$, $\delta=1$, $D=1/2$. More generally a randomized encoding preserves the deletion condition if each encoded deletion hides some original coordinate. Exact decoding preserves the bias. A decoder needing at most $t$ fixed positions per coordinate multiplies certificate size by at most $t$.

## Where construction spends the extra reads

For a query tree, agreeing on all positions read on an input forces the same query set and decision. The argument works for any record with this replay property. Group the accepting records by their exact set of reads. Each proper set contributes **zero** bias, since the event is determined without at least one coordinate. Thus the probability of reading everything is at least $D$ on each population.

In the example, the four equally likely vote patterns on the left contain an even number of yes votes. Three pass. The right has the other four patterns, one of which passes. Every correct procedure reads at least $2d$ on every input and all $3d$ on at least half the mass on either side. Read the first two blocks and read the last if they disagree. This achieves the lower bounds simultaneously.

These are decision-tree theorems with a fixed, known task. They give no separation of polynomial-time complexity classes. The distinction between certificate size and decision cost is classical. See [Buhrman and de Wolf](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf) and the [operational certification framework of Kayal et al.](https://arxiv.org/abs/2609.26757). The [certification problem studied by Blanc et al.](https://arxiv.org/abs/2201.07736) gives the input and charges for queries to the function. Here each query reads an unknown input position. The results connect these elementary cylinder tests to the [two-population inspection experiment](../inspections). No priority claim is intended.

## Reproduction

The [audit](../../LocalCertificateAudit.lean) lists the declarations in the [Lean sources](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `LocalCertificate`. Start with `Cylinder.all_trees`, `required_at`, `two_sided`, `full_bias`, `Blocks.ready_iff`, `Majority.both`, `Majority.search_lower` and `Majority.search_upper`.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.LocalCertificateSearch
lake env python3 -B ../../tools/witness-rigidity/replay.py LocalCertificateAudit
python3 -B ../../tools/witness-rigidity/compatible/certificates/checks.py
```

The independent checks consider all 256 three-bit predicates in both orientations. For $d=1,2,3$ they compare the ready cylinders of the two tasks on all 20,439 partial assignments and optimize every cost separately by dynamic programming.
