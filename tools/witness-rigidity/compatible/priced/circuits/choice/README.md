# Checking and choosing with shared negations

A verifier gets $x$ and a proposed label $w$. A selector gets just $x$ and must output one valid label. Allow any finite acyclic circuit with binary AND and OR gates, constants, NOT gates, arbitrary sharing and multiple outputs. Charge only for NOT gates. Use any encoding of the $q$ labels by pairwise incomparable Boolean strings, all different from the all-ones string. Invalid strings must be rejected. One-hot coding works for $q\ge2$.

**Sharp bound.** Suppose every input has at least one valid label and a circuit with at most one NOT gate verifies the relation. On a Boolean cube of any dimension there is a selector with at most

$$
\left\lceil\log_2 B(q)\right\rceil
\qquad
B(1)=1,\quad B(2)=2,\quad B(q)=2q-3\text{ for }q\ge3 .
$$

For every $q\ge3$ a relation on $n=2q-4$ bits attains this bound. This is the maximum possible NOT cost even for a prescribed multi-output function on $n$ bits. The two-label case is attained by requiring opposite one-hot labels at the ends of a one-bit cube. Each slice of that relation is a singleton, while the output must change between incomparable codes.

For the sharp family, **every** fixed increasing chain of inputs admits a selector with at most two NOT gates on that promise. These circuits may disagree where their chains meet. A global selector cannot. Thus even with unlimited monotone computation and shared gates, the cost of choosing consistently can grow without bound while both the verifier and every chain considered in isolation have constant cost.

## A four-bit example

Write the input as two subsets $U,V$ of $\{1,2\}$. The all-zero and all-one inputs each have their own special answer. On the lower face $V=\varnothing$, choose a member of $U$ whenever it is nonempty. On the upper face $U=\{1,2\}$, choose a member missing from $V$ whenever one is missing. Away from the two faces either ordinary answer works.

At the common input $(\{1,2\},\varnothing)$ suppose the selector returns 1. Its answers along the following increasing chain are then forced.

| $U$ | $V$ | Answer |
|---|---|---|
| empty | empty | lower special label |
| 2 | empty | 2 |
| 1, 2 | empty | 1 |
| 1, 2 | 1 | 2 |
| 1, 2 | 1, 2 | upper special label |

A selector returning 2 at the middle faces the chain obtained by exchanging 1 and 2. Either way a single selector has to change four times along some chain. Each change includes a falling output bit. Five phases require three shared negations. A selector designed for this particular chain can return 2 throughout its interior.

## Exact circuit interface

[SharedNot.Computes](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharedNotCircuit.lean) appends one wire at a time to the available set of signals. Gates with identical truth tables can share a wire. Every gate may read any previous wires. On an arbitrary finite promise $X$, put $x\preceq y$ when every available input bit at $x$ is at most the corresponding bit at $y$. Fixed advice bits leave this comparison unchanged.

A prescribed output $f$ can be computed with at most $k$ NOT gates exactly when there is a phase function $a:X\to\{0,\ldots,2^k-1\}$ such that

$$
x\preceq y \implies a(x)\le a(y),\qquad
x\preceq y,\ a(x)=a(y) \implies f(x)\le f(y).
$$

[SharedNot.computes_iff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharedNotExact.lean) connects explicit binary circuits to the [earlier phase theorem](../../rounds/negations). Positive gates preserve comparisons. Negating a monotone test divides each phase into at most two. Conversely, successively negate the threshold at the middle of the remaining phase range. Every monotone bit needed in this construction is available as an OR over positive examples of ANDs over their true features. This last construction can be very large. The exact cost here ignores positive circuit size.

For a prescribed selector in an antichain code, the last conclusion above becomes equality of the chosen labels. [SharedNot.select_iff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharedNotChoice.lean) quantifies over selectors and phase functions together.

## Why verification costs just one

A set $C$ is order convex if $x\le y\le z$ and $x,z\in C$ imply $y\in C$. For an antichain code, one shared NOT gate suffices for verification **if and only if** the region $C_w$ accepting each fixed label is order convex.

Indeed the set of all accepting input-code pairs is then order convex. Any comparable accepted endpoints have the same code, which also forces every intervening code. Intersect its upward and downward closures. Membership in the first is monotone and the complement of the second is monotone. In reverse, a hole between two accepted inputs for one label yields the acceptance pattern $1,0,1$. Increasing the code to all ones appends a final zero. Two drops need at least three phases. See [SharedNot.verify_iff](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharedNotVerifier.lean).

A region with no rejecting extension can have a hole with only one NOT, as witnessed by the equality test on two bits. A code using comparable labels can make a selector monotone. These conditions matter.

## Counting phases across the whole order

Fix a priority list of labels with one fallback. Along increasing inputs, each convex region has three successive statuses, before, available and after. More precisely, use the sum of the indicator of its upward closure and the indicator of being outside its downward closure. This is nondecreasing. At comparable points, equality of the sum implies equality of both indicators, hence unchanged membership.

Add the status values for all labels except the fallback. Whenever that sum stays fixed between comparable inputs, the first available label stays fixed. Each label contributes at most two increases. A label valid at the bottom has a downward-closed region and costs at most one. A label valid at the top costs at most one for the same reason with order reversed. If the two agree, this is a constant selector. Otherwise choose a third label as fallback when possible. The total is at most $2+2(q-3)$ increases. See [the priority rule](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharedNotPriority.lean) and [the budget theorem](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SharedNotBudget.lean). This proof works for every finite bounded input order given order-reflecting and order-preserving observations.

## A family attaining the bound

Use nonempty finite coordinate sets $A,B$ and two surjections $u:T\to A$ and $v:T\to B$. An input consists of subsets $U\subseteq A$, $V\subseteq B$. The two special labels are valid only at the two extreme inputs. An ordinary label $t\in T$ is valid when

$$
(u(t)\in U\ \lor\ V\ne\varnothing)\ \land
(v(t)\notin V\ \lor\ U\ne A).
$$

The first conjunct is increasing, the second decreasing. Every input has an answer. At the middle $(A,\varnothing)$ move down by removing the coordinate $u(t)$ of the chosen label. The answer changes. Repeat to the bottom. Starting again at the same middle, move up by inserting the coordinate $v(t)$ of the chosen label until reaching the top. This forces $|A|+|B|$ changes. Hamming weight gives the matching upper bound in phases for **every** total relation. Taking $u=v$ equal to the identity gives $q=|T|+2$ and $B(q)=|A|+|B|+1$.

On a fixed increasing chain, one coordinate belongs to all nonempty first sets and one coordinate is absent from all proper second sets. Choose an inverse image of the first before $U=A$ and an inverse image of the second afterward. With the two special answers this uses at most four phases. The monotone circuit extension still works on the restricted inputs, using exactly the original input bits.

| File | Result |
|---|---|
| [SwitchMenuCube](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchMenuCube.lean) | Totality and convexity on every input |
| [SwitchMenuDeletion](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchMenuDeletion.lean) | Adversarial change of the selected coordinate |
| [SwitchMenuExact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchMenuExact.lean) | Exact budget for arbitrary surjections |
| [SwitchMenuSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchMenuSharp.lean) | Sharpness for every alphabet size at least three |
| [SwitchMenuChain](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchMenuChain.lean) | At most two NOT gates after restriction to any one chain |

## Scope and comparison

The fixed-function inversion criterion is classical [Markov inversion complexity](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Inversion/Markov.html). The ambiguity here is which function to compute. We keep the relation fixed and require a circuit to **output** a valid label. The verifier must also check this very relation on malformed inputs. Merely recognizing whether any label exists would give a constant on this family. The [earlier selection theorem](../../rounds/negations) permits arbitrary decoding of the transmitted bits. Here every output wire, including decoding, belongs to the circuit.

[Kardeş](https://arxiv.org/abs/2612.00464) studies size with a limited number of negations, including the significance of the budget one below Fischer's for single-output families. Here the output is a vector, the encoding matters and the number of positive gates is unrestricted. In the example one can inspect both input sets and choose the first allowed label in a fixed order in polynomial time. The separation is about inversions and consistency across observations. It gives no superpolynomial size or time lower bound.

## The sharp refinement by endpoint labels

Choose any finite subfamily $S$ of the labels covering all inputs. Let $q=|S|$, and let $m$ of these labels be invalid at **both** the least and greatest input. Then a selector exists with

$$
q+\max(m-1,0)
$$

phases. Indeed, charge one for each label available at an endpoint and two for each other label. Use a label of maximum cost as the fallback. Add one to the remaining sum for the initial phase. [SwitchFace.select_cover](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchFaceBound.lean) gives this bound for a one-NOT verifier. A label valid at both endpoints would suffice by itself.

The bound is sharp for each choice of positive numbers $l,r$ of bottom and top labels with no label in common, and **every** $m\ge0$. Here $q=l+r+m$. All examples below have total Boolean inputs. Labels are encoded by any antichain with a spare all-ones string.

### What testing on chains can certify

Suppose each label has an order-convex validity region on a bounded input order. The following are equivalent.

* Every finite increasing chain has a selector with at most two phases.
* This holds just on triples consisting of the bottom, any point and the top.
* Every input can be served by some label valid at one endpoint.

In the triple, the middle answer must agree with at least one endpoint. Conversely take the last place in a chain where a bottom label works. One such label handles the entire prefix by convexity. A top label working at the next point handles the suffix. This proof includes the cases of an empty prefix or suffix. See [SwitchFaceLocal](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchFaceLocal.lean). By the endpoint bound, passing these tests guarantees at most $q$ phases globally. It need not guarantee two.

### Sharpness when all labels occur at the endpoints

Take an $l$ by $r$ array of bits. Allow any empty row as an answer. Once every row is nonempty, allow any column containing a one. Row and column labels are distinct. These are downward and upward closed regions respectively.

Start at the all-ones array and delete the entire column just chosen, repeating until one full column remains. This forces $r-1$ changes. Now start at zero and, within that surviving column, fill the row just chosen. Each of the $l$ steps changes the answer. Both paths meet at the **same input**. Thus some increasing chain forces $l+r-1$ changes for every fixed selector. The cost is exactly $l+r$ phases, even though a fixed chain admits a single negation. With one column this is the full $n+1$ phases for $n=l$ bits. See [SwitchFaceGap](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchFaceGap.lean).

### Sharpness with interior labels

Use an $l$ by $m$ array $X$ and an $r$ by $m$ array $Y$. Write $Z$ for the bitwise complement of $Y$. Allow an empty row of $X$ or an empty row of $Z$, with separate labels. Call column $t$ ready for an array when every row is nonempty and the column contains a one. The $m$ further labels are the columns $t$ satisfying

$$
(\text{ready for }X\ \lor\ Y\ne 0)
\quad\land\quad
(\text{ready for }Z\ \lor\ X\ne 1).
$$

Here 0 and 1 denote entire constant arrays. This is an intersection of an increasing and a decreasing condition. If no row answer is available, choose a ready column of $X$ when $X\ne1$, or a ready column of $Z$ otherwise.

On $Y=0$ the preceding one-array argument forces at least $l+m-1$ changes up to $(1,0)$. On $X=1$ the same argument in reverse forces at least $r+m-1$ more starting there. The combined cost is $l+r+2m-1$ phases, attaining the bound. [SwitchFaceRestriction](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchFaceRestriction.lean) proves the restriction law for arbitrary label injections on increasing and decreasing faces. [SwitchFaceSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SwitchFaceSharp.lean) gives the circuit statement with the two sets of array bits as the only input wires.

This proof uses the same adaptive deletion principle as [selection among active requests](../../rounds/negations). The key issue here is consistency of the two forced parts of a chain in a single shared output circuit. Only the common input needs to agree, and the selector itself determines the chain.

## Verification

Run the following from the Lean project.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SwitchFaceGap
lake env python3 -B ../../tools/witness-rigidity/replay.py SwitchFaceAudit
lake build Mettapedia.Combinatorics.WitnessRigidity.SwitchMenuChain
lake env python3 -B ../../tools/witness-rigidity/replay.py SharedNotAudit SwitchMenuAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

Run `python3 -B check.py` in this directory. The independent computation examines 53,107 total relations on two input bits with two to four labels. It checks the one-NOT test directly on the full verification table and enumerates every selector on the 20,175 qualifying relations. It also checks 1,046 maximal chains in the explicit family, all 1,024 selectors for the four-bit example, and the two coding controls.

Run `python3 -B faces.py` for the chain criterion and the array controls. The three-bit cube has 459 ordered two-label convex covers and 20,994 three-label convex covers up to reordering, of which 17,065 pass the triple test. The script enumerates all selectors for these covers, then checks the two face arguments against every priority order at five parameter triples.
