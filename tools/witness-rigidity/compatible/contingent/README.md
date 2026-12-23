# Which distinctions can a strategy use before its deadline?

Imagine a device with five possible faults. A technician can make two choices at each turn. The device reports whether a proposed fix works. An optional sensor can name **one fault the device does not have**. Any truthful report is possible, including the same report on successive uses.

Can that extra information help? For any two turns it is dispensable, on every system in the model below. With three turns some systems can be fixed using the sensor while a technician without it can fail forever. Every pair of faults, even every group of four, is compatible with a single sensor report. The first detectable difference is a group of five.

## The exact comparison

A sensor $R$ relates each input to one or more possible readings. Write $F_R$ for the nonempty finite groups of inputs compatible with a common reading. The subsets of a group are compatible too. This is the nonempty part of a [Dowker complex](https://arxiv.org/abs/1608.05432).

Suppose the base observation determines acceptance of **every** immediate answer. The controller starts with a set of hidden states having the same base observation. It can stop and answer, or choose one of $q>0$ actions. Its choice must be enabled throughout the current set. The system can take any allowed transition, revealing the new base observation. An extra sensor also reads a function of the hidden state, initially and after **every** action. Reading it is free. Nature can select different compatible readings on different visits.

[The comparison theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentArity.lean) says that the following are equivalent for any two total sensors $R,S$ on the same input type.

1. For **every** such system, input labelling and starting set, if a strategy using $S$ succeeds within $n$ actions then some strategy using $R$ succeeds within $n$.
2. Every member of $F_R$ of size at most $q^n$ belongs to $F_S$.
3. The transfer in item 1 holds just for all input labellings of a single deterministic system, the [hidden word](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentWord.lean).
4. On the [countdown tests](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentProbe.lean) with at most $q^n$ unfinished states, $R$ has no larger worst winning time than $S$.

The countdown tests may take much longer than $n$. The comparison concerns winning possibilities. An efficient method for translating strategies would impose an additional demand. For ordinary deterministic sensors, pairwise agreement already determines all larger common groups. The higher thresholds become relevant with overlapping reports.

If acceptance is hidden, the [exact threshold](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentArity.lean) for a nonempty alphabet of $w$ terminal answers becomes

$$w(1+q+\cdots+q^n).$$

Here statements 1 and 2 still agree, and a [single deterministic test](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentScript.lean) forbids individual scripts including the stopping time and terminal answer. The countdown criterion uses this larger threshold.

### Why the threshold is sharp

A [strategy](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Contingent.lean) branches on reports. A [refutation](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentDual.lean) branches on actions. It identifies a disabled move or chooses one possible report to defeat each proposed action. At each node it must also defeat every immediate answer. A losing population can be reduced to a small subset keeping the **same refutation**. Each retained successor needs only one predecessor. With visible acceptance one world already witnesses terminal failure, and any nonempty retained subset witnesses it too. This gives one world per leaf, hence $q^n$. Hidden acceptance may charge one extra world per answer at every node. The [support theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentSupport.lean) allows an intermediate bound for other terminal predicates.

Transfer follows by restricting to small groups at the first reading, then inducting on the remaining time. [Repeated observations](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentComparison.lean) do not require a fixed recoding of individual reports. For necessity, any critical population can be [labelled onto a smaller separating group](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentCritical.lean). One sensor can keep giving a single uninformative report forever. Every initial report of the other leaves a proper subpopulation.

In the visible test a world is a forbidden word of length $n$. A mismatch wins at once. A complete match loses forever. The report announces success or the remaining length. On the whole population any strategy has a matching word. Removing just one word makes a strategy possible, and for $q\ge2$ its minimum cost is exactly $n$. Two initial labels suffice to win in one step for $n>0$. These [deadline and advice results](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentDeadline.lean) distinguish the size of a refutation's support from the amount of useful information.

Even the **set** of possible next reports agrees across states with the same report. An action can be matched by a differently named action. By contrast, if each named action predicts its own next observation in a deterministic system, [one and the same strategy transfers](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentDeterministic.lean) across each observation class.

## An exact price for overlapping reports

Suppose every unfinished population is represented by a nonempty set of hidden states that share a report. Count each possible set once. [Any finite winning time](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentHorizon.lean) is at most that count, since an optimal run must realize every positive intermediate deadline. Only a finite catalogue of the unfinished populations is needed. When the reports partition the unfinished states into cells of sizes $m_i$, the bound is

$$\sum_i (2^{m_i}-1).$$

One fixed family of transitions [attains the bound simultaneously](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentExact.lean) for **every** cover on the same ordered set. The initial reading restricts the population, so the worst case ranges over all nonempty sets sharing a report. With twelve unfinished states the same dynamics give these times.

| Observer on unfinished states | Worst actions |
|---|---:|
| One cell | 4,095 |
| Two cells of six | 126 |
| Four cells of three | 28 |
| Exact state | 12 |
| Any report ruling out one state | 4,094 |

Treat unfinished states as bit positions. With action $a$ a higher bit stays, a lower bit can stay or activate $a$, and the selected bit can move to any lower position or to the goal. After the move the sensor may report the new state in any compatible way. For each nonempty admissible population the minimum time is its one-based position in binary order, skipping all populations that share no report. The [colexicographic proof](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentColex.lean) shows that the least active bit strictly decreases this order. Against any action, any earlier position can be met or exceeded by some reply. The general [ordinal characterization](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ContingentOrdinal.lean) also allows tied values in other systems.

To see why these tests recover distinctions, restrict to a group of $m$ inputs. The worst time reaches $2^m-1$ exactly when the entire group shares a report. Checking this on all small restrictions recovers precisely the part of the complex needed for the comparison theorem.

## Scope and related work

- The base semantics use the established belief-state construction for [strong planning under partial observability](https://doi.org/10.1016/j.artint.2006.01.004) and [games with imperfect information](https://arxiv.org/abs/0706.2619). The group structure also appears in [zero-error channel hypergraphs](https://dr-qubit.org/publications/E-assisted_zero-error.pdf). Here an adversary selects compatible readings. Expectations and priors play no role.
- For one unfinished report the countdown recovers the binary counter idea of [Ryzhikov, Theorem 4](https://arxiv.org/pdf/2405.19622#page=4), on NFA mortality with one letter per state. The construction here uses a local two-successor rule for a lower bit. The proof covers arbitrary overlapping reports, exact times of individual populations, and completeness for testing sensor comparisons. No priority claim is intended.
- This develops the [shared-answer model](../disclosure) for actions with feedback. It counts worst-case actions in a specified system. The hidden word example has exponentially many initial possibilities in its length. None of these bounds lower-bounds the time of unrestricted algorithms for a language in NP.

## Checks

The [Lean audit](../../ContingentAudit.lean) lists the exported results. From the repository root, run `python3 -B tools/witness-rigidity/compatible/contingent/checks.py`. The independent check computes synchronous winning layers for 1,155 partitions through seven states and 7,020 irredundant covers through five states. It compares all 125,247 resulting unfinished populations with the predicted ranks. It also solves response trees for 39,393 labellings and compares 39,069 ordered sensor pairs across four regimes.

From `lean/mettapedia`, run `lake env python3 -B ../../tools/witness-rigidity/replay.py ContingentAudit` for isolated compilation, axiom checks and fresh kernel replay.
