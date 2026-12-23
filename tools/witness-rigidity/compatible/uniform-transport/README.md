# How many states are needed to see the cost of committing early?

Two observers price the same decision. A decision pairs points in two finite populations with prescribed probability laws $p,q$. Write $W_d(p,q)$ for the minimum mean price of a pairing, allowing any nonnegative table with those margins. Revealing the observer before choosing the pairing can save

$$
P = W_{d+e} - W_d - W_e.
$$

This is the saving summed over the two observations. Divide by two for the expected saving under a fair choice. Zero means there exists a common optimal plan.

**Every pair of populations has equally large nonempty subsets of its two supports on which uniform probabilities give at least as large a saving.** More generally this holds for $W_c-W_d-W_e$ with three arbitrary real tables, including negative entries. The two separate plans on the subsets can even be chosen as matchings within the supports of two given optimizing plans.

There is also a sharp approximation theorem. For $m\ge1$ let $K_m$ be the largest value of $W_c-W_d-W_e$ on uniform subsets with the same size at most $m$. If the variation of $e$ within each column is at most $R$, then

$$
K_m \le \max_{p,q}(W_c-W_d-W_e) \le K_m+R/m.
$$

For two disagreement prices this gives an additive error of $1/m$ independent of the number of states. It bounds the size of one witness. There can be many subsets to test.

## Why this works

* Give the two plans opposite orientations. The margins cancel. A positive alternating cycle gives two matchings on the same pair of subsets. Subtract the smallest weight on it and repeat. If every such block admits a response at price at most the two separate prices plus $K$ per unit of mass, adding these responses proves the same bound on the original instance.
* On a block, list the first matching as $(x_i,y_i)$ and the second as $(x_{\sigma i},y_i)$ for a permutation $\sigma$. Start at every index and take $m$ successive positions, allowing repetitions. Close the second matching within each window. Only one shipment changes and its extra price is at most $R$. Uniform extraction handles repeated positions.
* Adding the responding plans and dividing by $m$ recovers both original margins exactly. Each starting index contributes one closing error. This gives $R/m$ per unit mass.

The cycle argument uses the classical [flow decomposition theorem](https://www.mit.edu/~andoni/s17_advanced/algorithms/mainSpace/files/scribe10.pdf#page=4). The assignment argument uses Hall's theorem and the [Birkhoff–von Neumann theorem](https://sites.iiserpune.ac.in/~kaipa/teaching/mth318/LN_2.pdf#page=57). We give the comparison, error estimate and examples together without claiming priority.

## Sharpness even for two binary prices on a common space

For $n>1$ take states $(i,b)$ with $i$ modulo $n$ and $b$ a bit. The readings are $i$ and $i+b$ modulo $n$. Each price is one for unequal readings and zero for equal ones, an ultrapseudometric.

| Smaller support size at most | Maximum of $P$ over all laws |
| --- | --- |
| $1\le m<n$ | $1-1/m$ |
| $m\ge n$ | $1$ |

To reach one, both individual readings must have identical laws and the complete records must have disjoint supports. Equality of the individual laws makes the signed mass differences at $(i,1)$ constant in $i$, with the opposite differences at $(i,0)$. Disjoint support then forces the two populations onto opposite sides of the entire cycle.

For integer prices, uniform extraction gives a grid of denominator at most the smaller support size. This follows by extracting a perfect matching inside the support of an optimal plan. Thus if $m(1-P)<1$ on a population with smaller support size at most $m$, a uniform subinstance already attains one. The example reaches $1-1/m$ by taking the same $m$ consecutive indices on opposite sides. The first reading matches perfectly, the second loses just one index and every pair differs on at least one reading.

The [tree comparison](../tree-transport) needs only two points per side to detect the existence of a conflict for tree prices. Here the **amount** of the conflict can require arbitrarily many.

## Verification

The [independent check](checks.py) prices repeated shipments by enumerating assignments. It verifies 569,344 comparisons on all pairs of binary two-by-three tables, 29,400 on seeded signed four-by-four triples, and 67,288 uniform cycle comparisons through $n=5$.

See the [Lean audit](../../UniformTransportAudit.lean) and [Lean modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Main results are `block_induction`, `extract_score`, `uniform_witness`, `worst_case`, `threshold`, `full_miss`, `Cycle.smaller_upper`, `Cycle.sharp`, `Cycle.maximal`, `Tested.bound` and `small_witness`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.UniformTransportApproximation
lake env python3 -B ../../tools/witness-rigidity/replay.py UniformTransportAudit
python3 -B ../../tools/witness-rigidity/compatible/uniform-transport/checks.py
```
