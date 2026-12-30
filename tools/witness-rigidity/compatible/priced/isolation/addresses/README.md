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
