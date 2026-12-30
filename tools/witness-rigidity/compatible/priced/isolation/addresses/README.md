# Addresses after erasures

A branching program can decide which bits to inspect using the values seen so far. To count the histories that can share a state, we need information about **every** set of inspected positions. There is a second requirement on the remaining positions. They must be able to force any address and either parity, so that a continuation can test what was remembered.

## One list for both requirements

Let $V$ be a vector space of size $2^d$ over the binary field, $d>0$. There is a list of $m=500d$ columns in $V$ such that every nonzero linear functional takes each value strictly between $220d$ and $280d$ times. For an input of $m$ bits take the sum of columns at the ones in a set $U$.

* On **any** $175d$ or more positions the image contains at least half the space. Any set of full inputs with a common sum therefore has size at most $2\cdot 2^m/|V|$. This works after **any** surjective linear projection, with the size of the projected space in the denominator. The set of inputs can be chosen adaptively.
* On **any** $280d$ or more positions one can realize any sum together with either prescribed parity of the selected bits.

[AddressMixFee](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixFee.lean) and [AddressMixSample](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixSample.lean) prove existence by finite averaging. Give each column weight six for a specified outcome of a nonzero test and four otherwise. The product has mean $5^m$. A violation costs at least $(6^{280}4^{220})^d$ and there are fewer than $2\cdot 2^d$ test and outcome pairs. The integer comparison $4\cdot 5^{500}<6^{280}4^{220}$ suffices.

[AddressMixErasure](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixErasure.lean) and [AddressMixSpan](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixSpan.lean) prove the two rank statements. Two distinct nonzero tests vanishing on the smaller set would give three nonzero codewords supported on its complement, counting their sum. Each has weight above $220d$ but the three weights together are at most $2\cdot325d$. On the larger set even a nonzero test constant at one is impossible, which also handles parity. [AddressMixWidth](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixWidth.lean) and [AddressMixBits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixBits.lean) convert these observations into the two claims for Boolean words, in `Balanced.bound` and `Balanced.fill`.

This uses the standard [small-bias condition of Naor and Naor](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/bias.pdf) and the elementary two-dimensional case of [generalized Hamming weight bounds](https://www.math.uzh.ch/aa/fileadmin/user/rosen/publikation/ro97a.pdf#page=3). The proof supplies existence with convenient constants. It requires no efficient uniform generator.

Run `python3 sample.py` here. On the full three-dimensional cube the same fractional thresholds give 1,752 projection checks and 93 joint recovery checks. A three-column subset can lose one dimension. Two columns can lose two, and a four-column affine plane can make parity redundant.

[Lean declaration audit](../../../../AddressMixBitsAudit.lean)

## What must two histories remember?

Fix a nontrivial binary vector space $X$ of size $q$. A first word $x$ on $I$ produces a Boolean data table on $X$ and a key $s\in X$, the sum of fixed weights at the ones of $x$. Assume that the table and key determine $x$, and that any weight occurs at most twice. A second word $a$ on $Y$ supplies the column sum in

$$
V=(X\to\mathbb F_2^2)\times X .
$$

Read the two high bits at $s$ and the low address $t\in X$ shared by all keys. Require even total parity and the following output to be one.

| High bits | Output |
|---|---|
| 00 | Data at $t$ |
| 01 | Indicator of $t=0$ |
| 10 | Zero |
| 11 | One |

Suppose we know the values on $P\subseteq I$ and $U\subseteq Y$, with $175d\le |U|\le 200d$ and the column list balanced as above. Treat the other bits as fresh inputs, in their original positions. **Any one residual function occurs on at most $2\cdot 2^{|Y|}/q$ full words**, among histories with these fixed sets. No rectangularity of the histories is assumed.

1. Complete the unknown first bits arbitrarily but identically in two histories. The remaining columns can still supply all high bits, a common low address, and either parity. Equal residuals force equal parity requirements. Distinct keys could independently select opposite constant outputs.
2. At a common key the two tables give identical outputs up to translation by the difference of the partial address sums. A nonzero high translation either exchanges the constants or sends the singleton block to a constant. The singleton pins the low translation. The data blocks must now agree. Together with the key this recovers all first bits inspected so far.
3. Vary the completion. For every reachable key the two partial high contributions agree, as does the shared low contribution. Each uninspected site can be the only fresh one bit, so the set $R$ of reachable keys has $2|R|\ge |I\setminus P|$. Projection onto these high bits and the shared low address costs at most a factor two in the fiber bound. The $4^{|R|}$ high-bit factor covers all $2^{|I\setminus P|}$ completions of the first word.

[AddressMixMarker](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixMarker.lean) and [AddressMixView](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixView.lean) prove the translation and key claims. [AddressMixSplice](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixSplice.lean), [AddressMixCode](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixCode.lean) and [AddressMixProject](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixProject.lean) handle the two parts of the input. [AddressMixRead](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixRead.lean) defines the test. [AddressMixForced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixForced.lean) and [AddressMixMass](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixMass.lean) prove the residual bound.

Run `python3 views.py` for direct truth tables. The marker distinguishes all data and offset pairs at $q=2,4,8$. Replacing it by a zero block produces collisions. For the full five-dimensional column list at $q=2$, observing twelve columns inside each linear hyperplane and varying the first-word mask gives 248 patterns. The largest class has 8 of 256 equal-mass inputs after grouping the second words by their partial sum and parity. The general upper bound here is 32.

[Lean declaration audit](../../../../AddressMixMassAudit.lean)

## Counting across adaptive layers

For this test every deterministic program has at least

$$
\frac{(25d+1)\,2^{|I|}\,q}{2}
$$

distinct residual functions over its reachable histories. A residual fixes the observed bits and otherwise takes a fresh word. The count applies to **states** if the program never repeats a probe on any input. A program with unrestricted reuse may represent many distinct residuals by one state.

* [AddressMixParity](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixParity.lean) and [AddressMixHistories](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixHistories.lean) show that until $200d$ second-word positions have been read, every prefix has an accepting extension. This follows by choosing the high constant-one block and the correct parity. Flipping any fresh bit of an accepting completion spoils parity. The essential positions of the residual therefore recover the complement of the full inspected set.
* [AddressMixVisits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixVisits.lean) shows that a read-once program passes each specified count on **every input**, including rejecting inputs. It cannot stop while an uninspected site is essential, and a fresh probe increases the count by at most one.
* [AddressMixLayer](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixLayer.lean) tags each input at each of the $25d+1$ layers from $175d$ through $200d$ by the residual there. Equal tags force equal layers and inspected sets, including when the histories chose different orders. The preceding mass bound controls the number of inputs with that tag. Dividing the number of pairs by the bound cancels $2^{|Y|}$.
* [AddressMixLower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixLower.lean) applies the [exact characterization by residuals](../residuals/README.md) to transfer the result to the residual family of any program. The test only constrains eventual acceptance. The same lower bound applies to any family of predicates containing the test and closed under a choice of essential binary split at every nonconstant member.

Run `python3 -B histories.py` for all $3^9$ partial assignments of a small instance using six independent columns with parity attached. It checks support recovery for all 15,904 extendible histories. The zero residual arises with 210 different masks, illustrating why extendibility matters. This instance checks the parity argument alone.

[Lean declaration audit](../../../../AddressMixLowerAudit.lean)

## A scan with one final query

Choose $b$ distinct addresses in $X=\mathbb F_2^\ell$. The first word has $b$ data bits and $\ell$ auxiliary bits. Place the data at the chosen addresses and pad the remaining entries by zero. The key is the sum of the addresses of the one bits plus the auxiliary word interpreted as a vector. Recovering the data and key also recovers the auxiliary word. Each weight occurs at most twice, once among the data addresses and once among the basis vectors.

Give only the $b$ data bits a second physical position. The physical program works on **all** assignments to both copies. Identify the copies to obtain a program for the original test with the same states.

1. Scan the first word accumulating its parity and key.
2. Scan the second word accumulating total parity and only the address at that key. The key remains stored.
3. Reject odd parity. For even parity, the marker, constant blocks and padded slots need no query. A genuine data slot requests its second physical copy and returns the bit directly.

For $n=b+\ell+|Y|$ and $q=2^\ell$, this takes $8nq^2+b+2$ states, including the two terminals. It allows arbitrary skipping of unused copies. The physical probe list has no repetitions, and its image under identification has at most one probe beyond first occurrences. This bound holds on every input, including rejections.

[AddressMixScan](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixScan.lean), [AddressMixOnce](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixOnce.lean) and [AddressMixDouble](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixDouble.lean) prove a general result for a register scan followed by an optional indexed query. [AddressMixFold](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixFold.lean) and [AddressMixRegisters](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixRegisters.lean) verify both accumulation phases. [AddressMixData](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixData.lean), [AddressMixProgram](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixProgram.lean) and [AddressMixReread](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixReread.lean) prove correctness, the logical trace bound and the exact size for this construction.

Run `python3 -B scan.py` for a direct check on 655,872 physical inputs with $b=1,2,3$, using a basis for the second-word sum together with parity. This includes inconsistent copies. Among consistent inputs 8,208 use the final query. Every doubled site can be the one selected.

[Lean declaration audit](../../../../AddressMixRereadAudit.lean)

## Two copies attain the exponential factor

**For every $b\ge 1$** there is a Boolean function with a read-once program of $Q$ states on at most $2503b$ physical inputs, $Q\le 80200b^3$. Identify $b$ disjoint pairs of bits, without negating them. Each other bit stays separate. The resulting function has the following properties.

* It has a program on the **same state set** that halts on all inputs and repeats at most one probe on each run.
* Every globally read-once program for it has at least $2^b Q/321$ states, including terminals. The order can depend on previous answers and the program can skip bits.
* Every deterministic program for it has at least $2^b Q/321$ distinct residuals, regardless of the number of repeated probes.

See `sharp` and `Separation.factor` in [AddressMixSharp](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixSharp.lean). The general [upper bound for identifying variables](../residuals/README.md) is $1+(Q-1)2^b$. Together these give the worst-case ratio $\Theta(2^b)$ of minimum read-once sizes, even with only multiplicity two. One extra read helps because **the identity** of the repeated bit can vary. A single fixed bit permitted to repeat would only give a factor of two by the same upper bound.

For the comparison take $\ell=1+\lfloor\log_2 b\rfloor$, $q=2^\ell$, $d=\ell+2q$ and $|Y|=500d$. The first word has $b+\ell$ bits, so our lower bound is $(25d+1)2^b q^2/2$. The size on the physical side is $8(b+\ell+500d)q^2+b+2$. [AddressMixScale](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixScale.lean) and [AddressMixBounds](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/AddressMixBounds.lean) check the ratio and the existence of the balanced column list. The result uses nonuniform choices and unrestricted transitions between finite states. The function itself admits small circuits by unrolling the short program.

[Bollig and Wegener](https://eccc.weizmann.ac.il/report/1995/042/download/) already establish exponential projection separations with multiplicity two. [Savický and Žák](https://www.sciencedirect.com/science/article/pii/S0304397598002199) use pointer functions for their hierarchy with a limited number of additional reads. The comparison here tracks the ratio to **total physical size** as a function of the number of doubled variables, including the cost of addressing, with a single additional read. The [distance-based example](../residuals/README.md#a-matching-size-ratio) has a smaller constant and uses many copies.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AddressMixSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py AddressMixSharpAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/addresses/sizes.py
~~~

The last command checks 13,033 sizes, including neighbors of powers of two. At 13,018 sizes these particular numerical estimates fall short of replacing 321 by 320. This tests the arithmetic of the estimates. There is no claim of optimality for the constant.

[Lean declaration audit](../../../../AddressMixSharpAudit.lean)
