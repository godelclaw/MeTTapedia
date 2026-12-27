# How much is a remembered negation worth?

In the [selection problem](..), a known finite menu must serve an unknown set of active requests. The answer can be any witness serving at least one of them, with an explicit absence outcome if none is serviceable. Let $t$ be the minimum number of menu witnesses covering all individually serviceable requests.

Fix the visible batch widths $m_1,\ldots,m_r$. Compute $k$ shared negations of monotone tests, each allowed to read the input and all earlier inverted bits. Every visible batch can use the input and these same signals in an arbitrary monotone computation. Its choice of computation may depend on the entire visible history. The final decoder receives **only the visible history**.

**Exact theorem.** A selector exists if and only if $t<C$, where

$$
C = \sum_{j_1=0}^{m_1}\cdots\sum_{j_r=0}^{m_r}
  \min\left(2^k,\prod_{i=1}^{r}\binom{m_i}{j_i}\right).
$$

Even if the controller may instead read $k$ arbitrary private yes/no answers at stages of its choice, with full branching on those answers, the same threshold holds. The $k$ bound is per execution. The visible widths remain fixed. The lower bound needs only finite inputs, and the construction covers arbitrary sets of requests.

## Two rounds of two bits each

With one remembered negation there are **14** possible messages on an ordered chain, enough for a menu needing 13 representatives plus absence. Here is a code, with a space separating the two batches in each message.

```text
00 00   00 01   00 11   01 00   01 01   01 11   11 00   11 01   11 11
00 10   10 00   10 10   10 11   11 10
```

Read left to right, then change lines. The first batch increases by inclusion within each line. For each fixed first batch the second batch does likewise. Negating the threshold for changing lines makes that distinction available at both rounds. Send the index of the last live witness in an ordered cover, reserving index zero for absence.

If the negation [expires after its own batch](../negations), the maximum is $4\cdot 3=12$ whichever batch uses it. At a first reply common to both lines, the second round can no longer use the hidden distinction between them.

## An exponential separation

Take $2k$ rounds of **two** bits with a total of $k$ negations. Allow the expiring model to distribute its negations adaptively over the rounds. The effective number of messages in that model is exactly $12^k$. Each round starts at three messages, and only its first negation improves this to four. Assigning one gate in each of $k$ rounds suffices.

| $k$ | Expiring | Persistent | All bit strings |
|---:|---:|---:|---:|
| 1 | 12 | 14 | 16 |
| 2 | 144 | 212 | 256 |
| 3 | 1,728 | 3,272 | 4,096 |
| 4 | 20,736 | 50,960 | 65,536 |
| 8 | 429,981,696 | 3,119,792,384 | 4,294,967,296 |

The persistent model retains at least half the full $16^k$ alphabet, giving a ratio of at least $(4/3)^k/2$. Indeed, let $F(n,k)$ be its capacity on $n$ two-bit rounds. The three rank sizes are $1,2,1$, so $F(n+1,k+1)=2F(n,k+1)+2F(n,k)$. Induction gives $F(n,k)+F(n,l)\ge 4^n$ whenever $k+l\ge n$, using $F(n,k)=4^n$ for $k\ge n$. Take $n=2k$ and $l=k$. For every $k\ge3$ an equality relation on $12^k$ names gives a concrete separating problem (`separates`).

## Why a chain packing is the right invariant

**Any output order.** Let $Y$ be a partially ordered set of possible reports. It can be infinite. Suppose that on each finite chain of inputs the set of reports can be covered by $g$ chains in $Y$. Also suppose that the implementation permits every report having a nondecreasing phase index below $g$ and ordered output on comparable inputs in each phase. Then selection is possible exactly when some finite union of at most $g$ chains in $Y$ contains more than $t$ points (`criterion`).

To see necessity, start from a finite set of requests detecting each possible failure of representation. Repeatedly remove every request served by the current answer. This [forces at least $t+1$ answers](../negations#proof) along one chain of inputs. Conversely, assign each point in a packing to a visiting chain, sort by chain and then by the size of its principal ideal in the finite packing, and encode the monotone priority index. With free decoding this implements choice.

**What order on reports?** A batch is a set of true bit positions ordered by inclusion. Two different visible histories are ordered precisely when at their first differing batch the earlier set is a proper subset of the later one. This is the lexicographic product order. Later batches can branch freely on an earlier difference. The theorem `visible_extension` extends a monotone report on reachable signal values to actual monotone maps for every prefix, including prefixes never reached. `shared_iff` relates this implementation to the [ordered phase characterization](../negations) with $g=2^k$.

For arbitrary private bits, label each execution by its hidden answers. On comparable inputs with the same label, visible reports are ordered. Conversely a label below $2^k$ can be read by $k$ private bits before reporting (`read_iff`). The labels can be unordered. The two models agree on selection because the packing argument may change the encoding. They differ for prescribed messages. The one-bit sequence $1,0,1,0$ on four ordered inputs uses one arbitrary hidden bit but requires more than one negation, since it has two descents.

**Which packings are attainable?** Give each single batch its Hamming weight as rank and each history its tuple of ranks. A strict comparison raises rank. Thus at rank $j$ the packing uses at most the smaller of $g$ and the number of histories at that rank. Equality holds simultaneously at every rank.

The general lemma `System.product` handles any pair of strictly ranked orders admitting balanced increasing sections for every finite multiplicity. First choose $g$ sections in the first order. For each first point $x$, choose sections of the second order indexed only by the visitors to $x$. Two equally ranked first points have visit totals differing by at most one. After distributing each total evenly over the same number of second points, any two resulting counts still differ by at most one. This proves closure under lexicographic products. The [Boolean construction](../balanced) supplies the base case. Taking distinct visited points proves the displayed formula.

For a continuation-dependent price in any preorder, use requests consisting of a continuation and a budget. A witness must be compatible and affordable. The theorem `priced` uses the minimum cover of this menu. For a protocol chosen separately for every submenu, `uniform` replaces $t$ by the maximum size of a [family with private continuations](../..).

## Related results and scope

The chain packing parameter is classical. [Greene's theorem, with a Lean formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/Algorithms/Lean/MaxFlow/GreeneKleitman.html), minimizes the sum of clipped sizes over partitions into antichains. Here the rank partition attains that minimum. The direct proof also supplies balanced sections of every multiplicity. Compare [Greene and Kleitman on regular chain covers](https://timothychow.net/mathstuff/greene-kleitman.pdf#page=9).

[Monotone decision trees](https://arxiv.org/abs/2301.00136) measure the query cost of computing a Boolean function. [Markov's inversion theorem](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=291) treats shared negations. Here the task is relational and the visible history can encode any correct choice. The separation measures persistent access to hidden information under a fixed schedule. As in the single-batch case, monotone computation and decoding are free, and the code may depend on the entire menu. No size, compilation-time or uniform running-time bound follows, including for unrestricted Boolean circuits.

## Verification

| [Lean sources](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) | Results |
|---|---|
| [LexChains](../../../../LexChainsAudit.lean) · Rows → Systems → Bundle → Boolean | Balanced rank systems, closure under lexicographic products, Boolean base |
| Capacity → Packing → Code, Distribution | Arbitrary partially ordered alphabets, optimal packings, recursive evaluation |
| [PersistentChoice](../../../../PersistentChoiceAudit.lean) · Criterion, Visible → Shared → Adaptive | Selection, realization on all signals, private observations |
| Exact → Retention → Gap, Oscillation | Price threshold, exponential separation, distinct report classes |

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceGap Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceOscillation
lake env python3 -B ../../tools/witness-rigidity/replay.py LexChainsAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py PersistentChoiceAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/rounds/persistent/check.py
```

The [independent checker](check.py) uses a minimum-cost flow on comparable pairs, with one unit of reward for visiting a point. It checks 2,817 counts across 67 schedules, including zero-bit rounds. A separate enumeration of 196,112 ordered pairs of full two-round trees verifies the one-negation maxima in dimensions $(1,2),(2,2),(3,2),(2,3)$. Exactly 32 of 256 tree pairs attain 14 in dimension $(2,2)$. The explicit code above is checked on all 8,192 subsets of 13 names.
