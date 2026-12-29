# Choosing filters across independent repetitions

A menu consists of several lists, indexed by $c$, on the same set $Z$ of filter labels. Assume every promised input has **exactly one successful label per list**. Each list therefore partitions the inputs. Write $w_c(z)$ for the number of inputs assigned to label $z$. A second condition, **full crossing**, means that every tuple of labels, one for each list, occurs on at least one input.

Given an output word $z\in Z^n$, a mask $M(z)_i$ chooses the list supplying the filter at coordinate $i$ of that column. The solution set and the resulting filter both factor over the coordinates. The choice of list may depend on the entire proposed output word. Validity means every input word has a successful column.

## When a fixed choice is optimal

**Validity.** Under full crossing a mask gives a valid list precisely when it is [separated](../masks/README.md#the-classification). Every pair of distinct words must differ somewhere that uses the same list. In that case every input word has exactly one successful column, and the column loads are
$$
L_M(z)=\prod_i w_{M(z)_i}(z_i).
$$
Indeed, the input supplies a pool of labels at each site. A successful column is exactly a splice of these pools. Full crossing lets us test all possible pools. See [ServiceSplice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceSplice.lean) and [ServiceAdaptive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceAdaptive.lean).

**Optimality.** Suppose some option $b$ is least in majorization, meaning that for each $c$ a doubly stochastic matrix sends $w_c$ to $w_b$. Choosing $b$ at every site minimizes the number of unserved requests **simultaneously at every capacity**, even among valid masks with cyclic dependencies. Apply the [two-mask theorem](../masks/README.md#adaptive-choice-and-majorization) with a constant output choice. [ServicePartitions](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServicePartitions.lean) identifies the unique-label loads with the price profile, so the exact number unserved at integral capacity $k$ is $\sum_z(L_M(z)-k)_+$. The proof in [ServiceAdaptive](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceAdaptive.lean) also compares the rational deficiency curves.

This concerns assigning distinct requests to slots at each label. There is no assumption about the time to find the successful column of a given input.

## When no option is least

Take 27 rows, each with a single solution. Each column contains exactly the solutions of its assigned rows. Use the following counts of rows with a given pair of labels, first list $A$ along the rows and second list $B$ along the columns.

| | 0 | 1 | 2 | $A$ total |
|---|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 3 |
| 1 | 2 | 3 | 7 | 12 |
| 2 | 3 | 2 | 7 | 12 |
| $B$ total | 6 | 6 | 15 | 27 |

Every entry is positive. The largest entry of $B$'s load vector exceeds the largest of $A$'s, while the two largest entries of $A$ sum to more than the two largest of $B$. [ServiceMenu](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceMenu.lean) builds the finite input type and proves the row counts and correspondence with isolation.

### Two sites

At capacity 81 there are exactly enough slots for all 729 requests. Every fixed pair of options leaves at least 180 unserved. Choosing $B$ first and then $A$ on labels 0 and 1, or $B$ on label 2, reduces this number to **162**. This is optimal even over simultaneous choices.

For two sites separation forces a sequential rule. Each site's choice ignores its own symbol. If both choices vary, take two labels distinguishing each choice. The opposite corners differ in both positions and agree in neither choice, contradicting separation. Therefore one choice is constant. [ServiceTwoSites](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTwoSites.lean) and [ServiceTwoCost](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTwoCost.lean) prove this classification and evaluate every such rule by summing over the three branches.

[ServiceTwoExample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ServiceTwoExample.lean) proves the optimum and a second obstruction. At capacity 144, $AA$ serves every request. Any valid mask serving all requests at 144 leaves **252** unserved at 81. Thus even allowing adaptive masks there is no single simultaneous optimizer for this pair of capacities.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ServiceTwoExample
lake env python3 -B ../../tools/witness-rigidity/replay.py ServiceTwoExampleAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/choices/pair.py
~~~

The control evaluates all 64 masks passing the single-site tests directly on all 729 inputs. Exactly 28 are valid. The four fixed costs at capacity 81 are 252, 198, 198 and 180.
