# Many certificates can work even when choosing one costs almost every bit

The task is to name a successful check. A name is a short string prescribing how to inspect a binary input. Each check returns a correct verdict or reports that it ran out of time. A selector may return **just the name**, without the verdict or the history.

There is a family with $n$ input bits and $n$ names in which a strict majority of the names work on **every** input, testing one name takes $o(n)$ reads, and every deterministic selector guaranteed to succeed must inspect $n-o(n)$ distinct bits on some input. The guarantee can be made arbitrarily close to one for a uniformly sampled name while the cost ratio still grows without bound.

## One instance proved in Lean

| Quantity | Bound |
|---|---:|
| Input bits | 1,048,576 |
| Bits in a name | 20 |
| Successful names on each input | At least 524,289 |
| Reads to check an arbitrary name, including timeout | At most 76,543 |
| Distinct bits read by a guaranteed deterministic selector in the worst case | At least 972,033 |
| Different counts of successful names within each verdict | At least 14 |

An unrestricted selector can read the entire input once. Random selection with checking is also attractive here. Since a strict majority work for every fixed input, independent uniform trials until success require fewer than two attempts in expectation. The deterministic lower bound concerns guaranteed success with a worst-case budget.

## A general law about histories

Suppose a Boolean decision $f$ has nonzero full parity coefficient on $n$ bits. Let every named check take at most $r$ reads and return only the right answer or timeout. Any successful selector must on some input read, together with the selected check, every bit. Thus **the selector alone reads at least $n-r$ distinct positions** on that input. If it returns a list guaranteed to contain a success, its reads plus $r$ times the list length reach at least $n$ on some input.

The proof composes the selector with the check. If every complete history missed a bit, flip one missing bit chosen from the history. Replay gives exactly the same history, hence the same choice of missing bit. This is a sign-reversing involution, contradicting the nonzero parity coefficient. The argument allows arbitrary deterministic branching and repeated reads.

Two further restrictions expose the role of the count of valid completions.

* If at least $d$ out of $m$ names work on each input and **fixed** read sets per name must reproduce successful verdicts, the sum of their sizes is at least $nd$. Every input position is sensitive somewhere. The $d$ successes on one endpoint must each inspect that position to avoid returning an incorrect verdict at the other endpoint.
* If checks adapt and every input has at least one successful name, the number $s_b$ of different success counts on inputs with verdict $b$ satisfies $r s_b\ge n$ for **each** verdict on a nonempty cube. The [witness moment theorem](../moments) applies to the names that return $b$. A fixed positive count within even one verdict would force $r\ge n$.

The second restriction is useful when comparing two proposed definitions of a witness. Requiring a uniform multiplicity of witnesses can destroy a separation even though many witnesses are allowed.

## Construction

Use a complete binary NAND tree of height $h$, so $n=2^h$. Assign one direction bit to each level. All internal nodes at that level use the same bit to decide which child to inspect first. A false child settles its parent immediately. Otherwise inspect the other child. There are exactly $2^h$ direction strings. The full parity coefficient stays nonzero since NAND on disjoint variables negates the product of the two unnormalized coefficients.

Let $A_h,B_h$ be the maximum, conditional on a true or false verdict respectively, of the **sum** of read costs over all direction strings before imposing the deadline. The exact recurrence is

$$A_0=B_0=1,\qquad A_{h+1}=A_h+2B_h,\qquad B_{h+1}=4A_h.$$

For a false verdict both children are true and both are inspected in both orders. For the most costly true verdict a false child is inspected twice over the two orders and a true child once. Each maximum can be achieved by combining worst inputs to the two subtrees. Their order bits may be shared because the verdict is independent of those bits.

Take the deadline $r=\lfloor 2\max(A_h,B_h)/2^h\rfloor$. Each failure costs at least $r+1$ before truncation, so fewer than half fail. The bound proved in Lean is $r\le 2(\rho-1/2)\rho^h$ for $\rho=(1+\sqrt{33})/4<2$. The alternative construction in `confident` increases the deadline to make the failure probability at most $1/(c+1)$ while a selector still needs more than $c$ times that increased deadline somewhere.

## What this establishes

The randomized evaluation of game trees is classical. See [Saks and Wigderson, 1986](https://www.math.ias.edu/avi/node/836). The work here uses an explicit family of orders shared by level, makes fast orders the witnesses, and connects selector cost to the number of observable success counts through the earlier trace theorem. We make no priority claim for the game-tree strategy or the reduction from selection to evaluation.

This is a query model. Computation between reads is free. The bound is linear in input length, and the construction itself gives easy randomized selection. It does not separate P and NP.

The [independent check](checks.py) enumerates every input and order through height four, verifies the exact recurrence and parity sums, and computes the joint cost histogram of two extremal rows through height twenty. It also checks that fixing the first direction can violate the aggregate bound.

The [audit](../../SeedChoiceAudit.lean) lists the [Lean results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) under `SeedChoice`. See `chosen`, `selection`, `menu`, `fixed_total`, `grow`, `majority`, `unbounded`, `spectrum`, `confident`, `possible` and `quantitative`. From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceSelector
lake env python3 -B ../../tools/witness-rigidity/replay.py SeedChoiceAudit
python3 -B ../../tools/witness-rigidity/compatible/selection/checks.py
```
