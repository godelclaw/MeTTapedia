# Balanced visits to every rank

Fix $m,g\ge 0$. There is a list of exactly $g$ maximal chains of subsets of an $m$-element set such that every $j$-element subset occurs on either

$$
\left\lfloor \frac{g}{\binom mj}\right\rfloor
\quad\text{or}\quad
\left\lceil \frac{g}{\binom mj}\right\rceil
$$

chains. Repetitions are permitted. The same list works for **all** ranks. For example, with $m=4$ and $g=9$, every singleton and every triple appears two or three times, while each pair appears once or twice.

This matters for [batch observations](..). Suppose the next stage distinguishes at most $k$ of the visits to any one point of rank $j$. Balanced multiplicities $n_x$ give $\sum_{|x|=j}\min(n_x,k)=\min(g,k\binom mj)$, simultaneously for every threshold $k$. Maximizing the number of distinct points at each rank alone only addresses $k=1$.

## Construction

Give a vertex of rank $j$ mass $g/\binom mj$. Split it equally among all immediate supersets and send the full set back to the empty set. The binomial recurrence makes incoming and outgoing mass equal. Handle the zero dimension and zero multiplicity directly.

**General rounding lemma.** Any finite loopless nonnegative rational circulation with positive vertex masses bounded by $g$ admits a permutation of $g$ slots per vertex. Every moved slot follows an edge of positive flow. The number moved at each vertex lies between its mass rounded down and its mass rounded up.

1. Fill unit slots in order. Distribute each edge proportionally to the occupied fractions at its two ends. Add each slot's unused fraction to its diagonal entry.
2. The matrix has every row and column sum one. Hall's theorem gives a permutation on its positive entries. Full slots must move and empty ones must stay.
3. For the Boolean lattice, start at all $g$ slots of the empty set. At each rank the paths are in bijection with the moved slots there. The inverse permutation gives surjectivity. This proves both nesting and the prescribed visit counts.

Uniform fractional visits are the classical [regular chain cover condition](https://2pcc.tcs.uj.edu.pl/archive/2pcc-Shariar-Shariari.pdf#page=82). Rounding follows also from [integral circulation with integer bounds](https://www.or.uni-bonn.de/tspbook/book.pdf#page=67) by splitting vertices. The Lean proof constructs the supported permutation directly and exposes its traversal for use in subsequent observations. It gives an existence theorem and charges no cost for constructing a code.

## Verification

| [Lean sources](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) | Results |
|---|---|
| [CirculationRounding](../../../../CirculationRoundingAudit.lean) · Slots → Support → Transport → Balanced | Unit slots, Hall condition, `Flow.round`, both integer bounds |
| [BalancedChains](../../../../BalancedChainsAudit.lean) · Adjacent → Uniform → Traversal → Existence | Degrees, conservation, bijection at each rank, `exists_balanced` |

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BalancedChainsExistence
lake env python3 -B ../../tools/witness-rigidity/replay.py CirculationRoundingAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py BalancedChainsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/rounds/balanced/check.py
```

The [independent checker](check.py) omits empty slots and finds a matching directly in the support graph. It verifies all paths and multiplicities for $0\le m\le 7$ and $g=0,\ldots,20,23,29,53$ in 192 cases, totalling 2,520 chains and 11,340 visits. A control on three bits chooses $\{0\}$ at rank one and $\{1,2\}$ at rank two. Both ranks have the right visit counts for one chain, but the transition fails inclusion.
