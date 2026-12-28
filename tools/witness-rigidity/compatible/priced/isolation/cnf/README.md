# Which witnesses can a CNF filter observe?

A column is a subset of the full Boolean cube. Its index succeeds on a formula if it contains exactly one model. Say that two CNFs are close at distance $c$ when at most $c$ clauses of each are absent from the other. We count distinct clauses and allow arbitrary width. Changing a single sign in a clause gives distance at most one.

## One list for every close pair

Consider any family of at most $2^b$ descriptions over $n$ Boolean variables. Define

$$
L=(2n+1)^{2c}(n+2)\,8(b+4nc+1).
$$

* There is a fixed list of $L$ affine columns with a common successful index for every close pair that shares a model.
* There is a fixed list of $L^2$ columns, each a union of two affine columns, with a common successful index for every close pair of satisfiable formulas. The selected models can be different.

Both lists cover every satisfiable description by the diagonal case. Empty affine fibers and repeated entries are allowed. The bounds are polynomial in $n,b$ for constant $c$. The list precedes the choice of a particular reduction within this family.

Consequently, a reduction that represents two opposite inputs by a close satisfiable pair cannot force **every** successful index in the second list to decode the target bit. This holds even if the decoder has unlimited computation on the index. It also holds with a visible summary that is equal on the two inputs when the list is used in that summary cell. An algorithm could still choose among successes in a way that conveys the answer. The argument gives no upper bound for computing such a choice.

### Proof

Write the two formulas as $A=C\land A_0$ and $B=C\land B_0$ using the common clauses $C$. At any model of $A$ pick one true literal per clause of $A_0$. Their conjunction defines a cylinder $U$ on at most $c$ coordinates. Every model of $B$ in $U$ is a model of $A$. The symmetric construction gives $V$.

For a common model, make both choices there. Inside $U\cap V$ the model sets agree and are nonempty. For disjoint model sets, take the two choices independently. Now $B$ has no model in $U$, and $A$ has none in $V$. The cylinders themselves can overlap outside $C$.

There are at most $(2n+1)^c$ padded literal lists. Precompile ordinary affine isolators simultaneously for every description restricted by every ordered pair of cylinders. The family of restricted descriptions has size at most $2^{b+4nc}$. The [finite isolation bound](../README.md) supplies $(n+2)8(b+4nc+1)$ columns. Intersect each with each pair of cylinders. These are still affine. In the disjoint case, use $U,U$ and $V,V$ separately and take a union of the two resulting columns. Include all ordered unions, with repetitions to cover the common case.

The local condition in `Protected` needs only a family of gates. A gate at a model of $A$ must contain that model and make the second relation a subrelation of the first. The proof of `pair_protected` is independent of clause syntax. Affine closure and the finite list bound enter at the precompilation step.

### Why the second affine piece matters

Take a visible prefix bit $p$ and $r$ tail bits. Common clauses say that $p=1$ forces the tail to equal $d$. Set $p$ to opposite values with unit clauses. At $p=0$ every tail works. At $p=1$ only $d$ works. An affine column isolating at $p=0$ contains at most one point at $p=1$, since the two nonempty fibers of a linear system are translates. Thus at least $2^r$ affine columns are needed to give a common successful index for every $d$. Matching columns fixing one tail attain this. The single union $\{p=1\}\cup\{(0,0^r)\}$ handles every $d$.

### Sources and checks

[IsolationEquations](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationEquations.lean) treats linear equations and intersections.
[IsolationWindow](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationWindow.lean) proves the clause certificate.
[IsolationPaired](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationPaired.lean) proves the abstract pair theorem.
[IsolationPerturb](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/IsolationPerturb.lean) proves the cardinalities and both simultaneous results, including the decoding obstruction.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.IsolationPerturb
lake env python3 -B ../../tools/witness-rigidity/replay.py IsolationPerturbAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/cylinders.py
~~~

Run from the Lean project. The control enumerates all common truth sets on one to three bits and all pairs of single additional clauses up to tautology, including an empty clause and an absent clause. It checks 172,965 pairs with a common model and 7,220 disjoint satisfiable pairs. It also enumerates affine fibers for the two-prefix example up to three tail bits.

The counting input is the classical Valiant–Vazirani method. [Dell et al.](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf) study the success probability and complexity of producing isolating reductions. [Cslib's Lean development](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/ValiantVazirani/Reduction.html) proves a probability bound and unique extension in a CNF encoding. Here the additional requirement is simultaneous reuse of the **same index** on two nearby descriptions. The proofs use the local finite counting lemmas in this repository.
