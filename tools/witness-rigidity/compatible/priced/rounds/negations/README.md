# The exact value of a shared NOT gate in a batch

Take the [active-request selection problem](..). Each batch can read the hidden request set through arbitrary monotone computations and $k$ shared NOT gates. It returns $m$ bits. Every gate may use the input and all earlier inverted bits of this batch. The next batch sees the reported bits and can choose a new computation from the whole visible history. The internal wires of the old batch are no longer available.

How many different replies can a batch produce on a chain of nested inputs? The exact maximum is

$$
B(m,k)=\sum_{j=0}^m \min\left(2^k,\binom mj\right).
$$

| Reply bits $m$ | No NOT | One shared NOT | Two shared NOTs | All patterns |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 2 | 2 |
| 2 | 3 | 4 | 4 | 4 |
| 3 | 4 | 6 | 8 | 8 |
| 4 | 5 | 8 | 14 | 16 |
| 5 | 6 | 10 | 18 | 32 |

The last column is attained exactly when $2^k$ reaches the size of the middle layer. Here are six replies in order along a chain with $m=3,k=1$.

```text
000   001   011   111   |   010   110
```

Every bit is nondecreasing within each part. A single shared negation of the comparison at the break allows all three bits to start a new monotone sequence there. Eight distinct replies are impossible because the weight-one and weight-two layers each contribute at most two.

## Exact selection theorem

Suppose a minimum representative family for the known menu has size $t$. A deterministic protocol exists for any specified family of allowed schedules if and only if **some** permitted list $((m_i,k_i))_i$ satisfies

$$
t < \prod_i B(m_i,k_i).
$$

This is `InversionBatches.finite_iff`. The lower bound needs only finite active sets, and the constructed protocol works even on infinite sets. For a known price system and each submenu of a finite universe, use the largest private family size in place of $t$ to characterize success on all submenus. The schedule can be fixed in advance. The protocol may be compiled separately for each menu. Arbitrary decoding and reuse of the reported bits are free.

### Proof

**1. Ordered phases.** Let $R$ be the comparison on the current input signals. Negating a monotone test retains precisely those comparisons in $R$ on which the test agrees. After $k$ negations the resulting batch has a monotone phase index in $\{0,\ldots,2^k-1\}$, with monotone output on every phase. Induct on the first test by assigning the lower and upper halves of the phase range to its two replies.

Conversely, test whether the phase index reaches its midpoint, negate that bit and recurse on the remaining phase index. At each step the test is monotone relative to the available signals. It extends to a monotone function on the ambient signal space by taking the upward closure of its positive examples. The final output bits extend in the same way. On a finite Boolean input space, an upward closure can be expressed by ORs of ANDs with constants. The model puts no bound on the number of these gates.

**2. Largest union of chains.** Within each phase the replies on comparable inputs lie on a chain of the Boolean lattice. A chain contains at most one set of any fixed weight. This gives the upper bound $B$. To attain every summand at once, use a symmetric chain decomposition and take up to $2^k$ longest chains. Each rank meets an initial segment of the chains ordered by length, giving equality at every rank. List the chosen chains consecutively, in increasing order inside each chain. This is a gate code for $B$ consecutive input levels.

**3. The lower bound needs a chain, despite overlapping answers.** Start with a finite family of requests detecting all failures of representation. Ask the protocol for its chosen answer. Deactivate every request served by that answer and repeat. Fewer than $t$ such steps cannot clear all serviceable requests. No returned answer can recur. Including the output after $t$ deletions gives at least $t+1$ distinct outputs along a single chain.

On a chain the first batch produces at most $B$ distinct replies. Gather every occurrence of each reply, including occurrences in different phases. On that subchain, all subsequent work uses the same continuation. If every realized product is at most $N$, each continuation has remaining product at most $\lfloor N/B\rfloor$. Induction bounds the number of outputs by $B\lfloor N/B\rfloor\le N$. Thus one realized path has product at least $t+1$.

**4. Attainment.** Use a fixed minimum cover and order its candidates in groups. If the remaining product is $c$, search up to $B-1$ groups of size $c$ with fewer than $c$ leftover candidates. The index of the highest priority group having a live candidate is monotone in the active request set. Include a default index for no positive group. Encode this single index by the gate code from step 2. On a hit, keep one group member in reserve and search the others. In the default case search the leftovers. Both cases have at most $c-1$ unresolved candidates and use the same remaining schedule.

## Scope and related work

The phase lemma is an order formulation of the mechanism in [Markov's inversion theorem for systems of outputs](https://web.vu.lt/mif/s.jukna/boolean/bool-V7.pdf#page=291). [CslibFrontier](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Inversion/Markov.html) formalizes the inversion theorem on Boolean circuit syntax. Here `wired_iff` identifies the comparison model with a sequence of monotone maps and explicit shared inversions. The chain argument uses the classical [symmetric decomposition of de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk](https://people.math.ethz.ch/~sudakovb/uniform-chain-decompositions.pdf#page=2). The combination determines a read cost for a relation with many acceptable outputs and adaptive choice of the next computation.

[Kardeş](https://arxiv.org/abs/2612.00464) studies size lower bounds under a limit on negations. Our monotone stages may have arbitrary size. In particular any single monotone Boolean output costs one bit and zero negations here, however difficult its small-circuit realization may be. This explains why the selection theorem alone cannot imply such a size lower bound or separate P from NP.

The budget is shared within a batch. For example, the eight replies in the order $0,1,3,2,6,4,5,7$ each represented in binary have at most one drop per coordinate. There are two separate positions with a decrease of the vector. One independent negation per output suffices, while a single negation shared by all three cannot work. Keeping unreported signals available to later batches also changes the model. The step gathering all occurrences of a reply requires those occurrences to have the same continuation with the same access to the input.

## Verification

| [Lean sources](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) | Results |
|---|---|
| [SymmetricChains](../../../../SymmetricChainsAudit.lean) · Lift → Decomposition → Longest → Capacity | Symmetric chains, maximum union and simultaneous equality on every rank |
| [InversionBatches](../../../../InversionBatchesAudit.lean) · Phase → Wires → Alphabet | Exact comparison model, `Gates.bound`, `Batch.code` |
| Paths → Lower → Groups → Exact → Threshold | Realized path, forced chain, selection theorem, price and saturation corollaries |

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.InversionBatchesThreshold
lake env python3 -B ../../tools/witness-rigidity/replay.py SymmetricChainsAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py InversionBatchesAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/rounds/negations/check.py
```

The [independent checker](check.py) enumerates 456,916 maximal-chain packings for 17 choices of dimension and chain count. On three inputs it tests every pair of output truth tables obtainable using a shared negation. Exactly 132 of 17,700 pairs can select a present candidate or correctly report absence. No pair of monotone bits alone works. It also checks the six-level code, the separate-output control and both ways to place a single negation across two batches of two bits each. The latter give exactly 12 distinct outcomes on a chain.
