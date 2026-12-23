# How much does a shortlist save?

There are $m$ blocks of $r$ bits and one shared bit $c$. A name points to a bit in a block. It works if its entire block is one, or if its own bit is zero and $c=1$. The promise is that some name works. Thus $c=1$ or at least one block is all ones. Throughout the cost formulas $m,r\ge2$.

For example, take four pairs and the shared bit. There are nine input bits and eight names. On every promised input at least two names work. Check one by reading its bit and, according to the answer, either its partner or the shared bit. A constructor only has to give names. It need not say which one works or why.

| Maximum number of names returned | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Reads needed with four pairs | 7 | 5 | 3 | 1 | 0 |
| Reads needed with two blocks of four | 5 | 3 | 2 | 1 | 0 |

## Exact costs

For a list of at most $k\ge1$ names guaranteed to contain a success, the exact worst-case number of distinct bits read is

$$
D(k)=\begin{cases}
0 & k\ge m+r-1,\\
\max\{1,\;mr+1-kr,\;r+1-k\}& k<m+r-1.
\end{cases}
$$

The lower bounds charge **only promised inputs**, and allow arbitrary branching and free repeated reads. The upper bounds read fixed positions once. In particular, with pairs, two reads verify a name and $2m-1$ reads are necessary and sufficient to find one.

Three constraints account for the formula.

* **Enough reads to decide.** Compose a selector with checks of all its names. This decides the promise on all inputs. Its full alternating sum is nonzero by multiplication over disjoint blocks. Pairing histories that miss a position by flipping one missed bit leaves this sum entirely on complete positive histories. Thus on some promised input the selector and the checks together read all $mr+1$ bits.
* **Enough names within a block.** On the all-ones history, the positions read and the names returned together must cover a full block. Otherwise set all remaining bits to zero and the switch to one. Every listed bit is one but its block is incomplete. If the switch was read this gives $d+k\ge r+1$ for $d$ reads. If a whole block was read this follows from $k\ge1$.
* **Coverage if the switch is unknown.** When fewer than $r$ bits were read on that history and the switch was skipped, the list must meet every block. With the switch off, any block can be the sole complete one. The full block plus representatives of all others require $d+k\ge r+m-1$. With no reads this bound is exact.

To attain the costs, a constant list can use an entire block and one name per other block. For $k<m$ read the switch and $m-k$ whole blocks. A known full block settles the problem. Otherwise the switch either makes a known zero work, or guarantees that some unread block is full. For $k\ge m$ read the switch and all but $\min(k,r)$ positions of one block. With the switch off, take one name per block. With it on, use a known zero or return all unread names of the chosen block.

## A stronger theorem about histories

Every correct adaptive strategy has a **promised input whose exact sequence of positions can be used on every input**. The answers may change the output list. The order and repetitions can stay exactly the same. Therefore any condition on the read sequence that holds on all promised runs of an adaptive strategy can be imposed on every run of a fixed strategy. This includes unequal prices, travel costs between positions and forbidden orders. Prices depending on answers and average costs fall outside the theorem.

The proof characterizes every sufficient set of positions. Call a block unfinished if at least one position was skipped. Two requirements on lists of size at most $k$ suffice.

1. Meet every unfinished block.
2. Meet some block and include **all** its unread positions.

If the switch was read the lists may differ. Otherwise one list must do both jobs. These conditions concern positions alone. To see sufficiency, any fully observed winning block supplies an answer. In the block from requirement 2, a known zero can replace its listed names without losing coverage of that block. If no zero is known there, the unread positions suffice when the switch is on.

For necessity, with a short list ($k<m$) answer with the switch off. Keep unfinished blocks capable of winning, answering zero on the last read of a block except when that would eliminate the last possible success. If every block ends up read, the positions suffice immediately. Otherwise every unfinished block can be the only winner, forcing requirement 1. At least one block was finished. This provides requirement 2 if the switch was read. If it was skipped, turning it on and filling unread bits by list membership forces requirement 2 for the same list. With a long list take the all-ones path. There is room for representatives of all blocks, and if no block was finished the same completion argument applies.

## The verifier behaves differently

Checking a proposed name adaptively takes at most $r$ reads. Start with its own position. A zero calls for the switch, a one for all other positions in the block. The fixed version takes $r+1$.

When $m\ge r$, these widths are optimal **even if the acceptable relation is redesigned** on the same names, with the same decision and at least $r$ successes on each promised input. To see the adaptive lower bound, take a single full block with all other bits zero. Flipping any of its $r$ positions kills every success. For fixed checks, at each sensitive coordinate at least $r$ names work on a positive endpoint and all must inspect that coordinate. The total size of the fixed sets is at least $(mr+1)r$ over $mr$ names. Some set has size at least $r+1$.

Thus branching saves a read in verification, while it saves nothing in guaranteed construction under any history restriction above. This is a query-complexity result. It leaves computation between reads free and gives no time-complexity separation.

## Context and checks

The [decision-tree survey by Buhrman and de Wolf](https://homepages.cwi.nl/~rdewolf/publ/other/tcs.pdf) covers classical polynomial and adversary methods. [Blanc et al.](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2023.18) study finding a small certificate given a function and an input. Here the task is fixed, the input hidden and each name an adaptive check. The proofs extend the [two-sided choice argument](../selection) to a one-sided promise and combine it with the position conditions above. No priority claim is intended.

The [independent program](checks.py) optimizes every query and every list size over 280,179 partial inputs in seven instances. It also checks the position conditions against every fixed panel in those instances. The [Lean audit](../../BlockChoiceAudit.lean) lists the exports of the [BlockChoice modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). See `restrict_complete`, `list_lower`, `fixed_iff`, `reuse`, `transfer`, `frontier`, `sharp` and `two_reads`. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py BlockChoiceAudit
python3 -B ../../tools/witness-rigidity/compatible/shortlists/checks.py
```
