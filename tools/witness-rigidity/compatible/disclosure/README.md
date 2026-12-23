# What must an observer remember to make a choice?

A sender sees an input. A receiver must return any valid answer, subject to a further restriction. When should the sender compress the input? For twelve independent bits the answer can change the required memory from **one bit to ten**. If the receiver can read the original bits again, **six adaptive reads** suffice with no stored message, and six are necessary in the worst case.

## Three different demands on the same information

Let $A_x$ be a finite set of valid answers at input $x$. A restriction $T$ arrives. The decoder sees $T$ and a message from an alphabet of size $r$. It must choose an element of $A_x\cap T$ whenever this intersection is nonempty. Every unpromised case allows arbitrary behavior. All protocols are deterministic, with free local computation in this first model. A fixed alphabet of size $r>0$ costs $\lceil\log_2 r\rceil$ bits.

For finite nonempty input and answer universes, all menus allowed and at least one valid input-answer pair, the exact costs are as follows.

| Demand | What the sender sees | Least alphabet size |
|---|---|---|
| Early disclosure | $x,T$ | Size of a largest induced matching in the incidence graph |
| Late disclosure | $x$ | Width of the distinct rows $A_x$ under inclusion |
| Verify an arbitrary proposed answer | $x$ | Number of distinct rows |

The last task asks for an exact membership bit even when the answer is no. If every row is empty, the early menu may be empty in the Lean formulation. The other two formulations require a total encoder. Repeated rows need no extra information.

**Why these three numbers?**

1. For a fixed $T$, retain a minimal subset meeting every feasible row. Each retained answer must have a private row that accepts only it among those retained. This gives an identity submatrix. Conversely, disclosing just the matched answers forces every diagonal entry to be used. The same proof works with any downward closed menu family, restricting the matching to allowed columns.
2. Two incomparable rows have private answers $a,b$ on opposite sides. The menu $\{a,b\}$ forces different messages. A chain of rows works with one message. Pick an answer in its smallest currently feasible row. [Dilworth's theorem](https://people.math.harvard.edu/~lurie/155notes/lecture20.pdf) supplies the optimal partition. The formal proof uses Hall's theorem with one spare endpoint per chain. Two-element tests alone force the full lower bound.
3. Two different rows disagree on some candidate. Conversely, the row itself answers every test. With public side information, count distinct rows separately in each public fibre.

[Shared answers](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Disclosure.lean) satisfy $K(S\cup S')=K(S)\cap K(S')$, where $K(S)=\bigcap_{x\in S}A_x$. Pairwise tests can miss a conflict of any arity. For $A_x=W\setminus\{x\}$, every proper group shares an answer and the full group has none. When $|W|\ge 2$, early disclosure needs two symbols and late disclosure needs $|W|$. Any two distinct alternatives already cover the early case, while all rows are incomparable.

[Delayed disclosure](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureLate.lean) also proves that an exact verifier's message suffices for promised construction with free computation. Turning that information into an answer within a time bound is a separate problem.

### Maximal completions

In the [compatible distinctions model](..), take $A_x$ to be the maximal admissible extensions of a partial choice $x$. Each new requirement $c$ intersects every row with the same set of extensions. By [the robust selection theorem](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureCompletion.lean), a label survives **every** common future join and menu exactly when each pair sharing it is comparable by implication of all future feasibility tests. The implication may run in a different direction for each pair. Equality of extension counts alone does not provide this comparison.

## Independent choices and joint restrictions

In a finite nonempty poset of width $w$, accept $y$ at $x$ if $x\le y$. Allow restrictions that are unions of at most $k$ order intervals. Each interval has a greatest answer, so $k$ answers suffice. Any $k$ singleton intervals are also available. Taking them from a maximum antichain forces $\min(k,w)$ messages when the restriction comes first. If it comes later, two singleton intervals already suffice to force $w$ messages. One interval needs just one message.

For subsets of $m$ elements, each interval fixes some bits and leaves the rest independent. By Sperner's theorem the width is $\binom{m}{\lfloor m/2\rfloor}$. At $m=12$ the [formal specialization](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureBoxes.lean) gives

| Maximum boxes | Early symbols | Late symbols |
|---:|---:|---:|
| 1 | 1 | 1 |
| 2 | 2 | 924 |
| 924 | 924 | 924 |

The [finite check](checks.py) also constructs all 924 labels explicitly by the [de Bruijn–Tengbergen–Kruyswijk chain construction](https://www.math.iitb.ac.in/~mks/papers/lbtk.pdf). It verifies coverage of all 4,096 inputs and checks that every pair in the middle layer can force different answers. Within a chain, viable inputs form an initial segment. The receiver can use any allowed answer covering the last viable input.

**Reading again.** Suppose the maxima of two boxes are $a,b$ and the promised input is contained in at least one of them. With no saved message, the exact deterministic query cost for the two alternatives is

$$
\min(|a\setminus b|,|b\setminus a|).
$$

Scan the smaller difference. A hit rules out one answer. A completely negative scan makes the other safe. For necessity, follow the all-zero input. Each unqueried position could hide a singleton, so every position of the alternative outside the chosen answer must have been inspected. The worst case over two boxes is $\lfloor m/2\rfloor$, attained by complementary halves.

[DisclosureReads](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureReads.lean) gives execution traces, sequential composition by substitution of continuations, additive read cost, and the matching adaptive lower bound. Reading the same bit twice costs two. Inserting irrelevant reads preserves every answer and can increase cost arbitrarily. Query cost excludes preparing the boxes and writing the result.

## If the budget itself arrives late

A sharper obstruction concerns one summary that must work at **all** deadlines. Give each stage $i$ two answers $(i,0),(i,1)$. At input $x$, a partial binary demand $d_i(x)$ can release one of them at tick $i+1$. Every other answer at that stage costs $i+2$. Available sets grow monotonically. At deadline $i+1$, every earlier stage has both answers available, and every later stage has none.

At each fixed deadline, two messages suffice for arbitrary menus. Yet the conflict graph of a summary valid for all deadlines can be **any finite simple graph**. Give each edge a stage. Release opposite bits at its endpoints and neither at other vertices. Exactly that pair of rows is incomparable at this deadline. Thus the least common alphabet size is the graph's chromatic number. Loops can pad an empty edge list on a nonempty population.

For total demands the optimal common summary recovers the full demand vector. On $m>0$ independent bits, this costs exactly $2^m$ messages, or $m$ bits, while each deadline separately needs only one bit. See [graph_iff and all_bits](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureBudgets.lean).

### From execution histories to distinction observers

[BudgetDisclosure](../../../../lean/mettapedia/Mettapedia/GSLT/Dynamics/BudgetDisclosure.lean) uses existing GSLT execution paths and Goertzel's [distinction calculus](../../../../lean/mettapedia/Mettapedia/Cybernetics/DistinctionCalculus/Basic.lean). Sum supplied step prices along the recorded history. Report every answer reachable within each budget. The resulting crisp tolerance identifies states with equal reports.

* Path concatenation adds spent cost. A carried bisimulation that matches prices in both directions and preserves endpoint reports transports each path at its original cost. Related states are then indistinguishable to this observer.
* In the one-step realization of the deadline example every source can emit every answer. All sources are ordinarily bisimilar. Varying the transition prices makes the cost observer separate all bit vectors. The prices are prescribed weights, with no claim about physical execution time.

**Reading a history or carrying an accumulator.** The theorem `history_iff` identifies two ways to obtain the same enriched endpoints. Label an execution's steps by elements of a monoid and multiply them in chronological order, starting at an arbitrary accumulator. Equivalently, execute in the [graded system](../../../../lean/mettapedia/Mettapedia/GSLT/Core/GSLTConstructions.lean) with the accumulator in the state. Every step must have exactly the grade given by its label. No commutativity is required. With natural-number addition, `attainable_iff_lift` identifies the two budget observers. The one-step example satisfies the grading hypothesis by `star_accounts`.

This connects path histories, costs, bisimulation and tolerances at the level of observations. A comparison with particular wrapped process calculi would additionally need a price-preserving operational interpretation.

## Verification and complexity cores

Replace a shared answer by a shared *method*. Its domain of success consists of the inputs on which it produces some valid answer. Different inputs can receive different answers. For a countable nonempty family of methods, assume that each solvable input has a method, each bounded set of inputs is finite, and every two success regions are contained in the success region of a combined method.

[DisclosureCore](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureCore.lean) proves that a single method fails to exist for the whole solvable domain exactly when one can choose a sequence of solvable inputs of strictly increasing size on which **every fixed method eventually fails**. At stage $n$, combine the first $n+1$ methods with methods for all small solvable inputs. If no method covers the whole domain, some larger input defeats the combination. The sequence need not be efficiently generable.

[DisclosureMachine](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureMachine.lean) instantiates this theorem. A program has a finite table, two binary stacks and a fixed exponent $b$. It gets $(|x|+2)^b$ ticks. A method is a fixed finite list of programs and literal outputs. A fixed clocked verifier with input and candidate on its stacks checks the answers. Its acceptance requires exactly the one-bit word $[1]$ on the right stack. Since a transition pops at most one bit and halting takes a tick, accepted witnesses are polynomially bounded. Appending lists realizes union of success regions, selection returns only verified answers and the charged steps have a polynomial bound. The fuel canary changes an actual outcome.

These are sufficient conditions for a search core in this model. The equivalence does not exhibit a verifier with such a core. There is also no formal simulation here identifying the machine model with a standard definition of P. The information bounds, even the exponential alphabet sizes, give no superpolynomial time bound. No separation of P and NP follows.

### Applying the distinction to a forced message

[Goertzel's proposed route](https://arxiv.org/abs/2510.08814) requires a common message from every satisfying witness. There are two separate tests here.

* Give each world the singleton row containing its required message. By `shared_iff`, a decoder from the public observation exists exactly when every populated observation fibre has a common message. Two incompatible singleton rows in one fibre are an information obstruction, independent of clock speed. This test assumes an inhabited message space so unused observations can receive a default.
* Once that consistency condition holds, ask for a single method within the intended resource bound. The [clocked bit-family equivalence](../../../../lean/mettapedia/Mettapedia/Computability/PNP/ClockedKpolyBridgeEquivalence.lean) explains why attaching an unused clock to labels cannot prove such a bound. The [operational interface](../../../../lean/mettapedia/Mettapedia/Computability/PNP/V13ClockedKpolySemantics.lean) additionally constrains program descriptions and evaluation. Our two-stack instance directly charges execution but supplies no lower bound for that interface.

## A test on ternary quadratic observations

The [OpenGoat problem](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2) asks for $2^m$ legal outputs of any quadratic map $P(x)=b+L(x)+B(x,x)$ that separates legal and illegal words. Here is a sufficient condition involving only the mixed terms.

Write $v(x)_i=(0,x_i)$ for a legal word of $m$ trits. Let $h_i(a)$ change the first entry at site $i$ by $a$. Legality of $v(x)+h_i(a)$ for $a=1,2$ determines $x_i$, since the two illegal letters are $(1,2)$ and $(2,1)$. Put

$$
D_i(x)(a)=B(v(x),h_i(a))+B(h_i(a),v(x)).
$$

Suppose a label has $q$ possible values. Require that every two different words $x,y$ with the same label have some differing site $i$ at which $D_i(x)=D_i(y)$. If $P(v(x))=P(v(y))$, the two shifted outputs agree for each $a$ by bilinearity. The separator then forces $x_i=y_i$, a contradiction. So the output and the label together verify every predicate on the vertical cube. In particular

$$
q\,|P(\mathrm{legal})|\ge 3^m.
$$

Reveal $k$ exceptional trits as the label. If every other mixed reading depends only on these and strictly earlier trits, take the first differing site. This gives $3^{m-k}$ legal outputs, enough for the target whenever $3^{m-k}\ge 2^m$. Both pure quadratic parts can be arbitrary.

**Limit.** If the reading at each site determines that trit, every such auxiliary label is injective. For each of the [three minimum-dimensional single-site marks](../minimum) the mixed second difference already does this. The probe method then yields just one as a lower bound. [DisclosureTernary](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisclosureTernary.lean) proves the conditional bound, obstruction and scalar check. The unrestricted question remains open here.

## Context and checks

The comparison builds on [zero-error set coordination](https://arxiv.org/abs/1505.01110), the compatible-extension perspective of [Bennett](https://arxiv.org/abs/2301.12987) and [Goertzel](https://arxiv.org/abs/2510.08814), and [Lynch's complexity cores](https://groups.csail.mit.edu/tds/papers/Lynch/jacm75.pdf). The early formula uses induced matchings of the incidence graph. [Pohoata, Yang and Zhang](https://arxiv.org/abs/2501.17149) study induced matchings in its complement for Helly-type questions. The two uses have different quantifiers. No priority claim is intended.

The [audit](../../DisclosureAudit.lean) covers the finite and machine theorems. In the configured Lean project, run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py DisclosureAudit
lake build Mettapedia.GSLT.Dynamics.BudgetDisclosure
lake env leanchecker --fresh --verbose Mettapedia.GSLT.Dynamics.BudgetDisclosure
python3 -B ../../tools/witness-rigidity/compatible/disclosure/checks.py
```

[Independent checks](checks.py) enumerate 8,192 incidence tables of shapes $3\times4$ and $4\times3$, including empty and duplicate rows. Minimax search covers 2,667 unordered pairs of distinct alternatives through six bits. The deadline check runs through all 1,024 simple graphs on five vertices. Of 729 one-site scalar quadratics, 18 separate the legal letters. Each has a fully informative mixed reading. A three-site triangular control has 245 legal outputs and no nonzero direction on which its entire quadratic part vanishes.
