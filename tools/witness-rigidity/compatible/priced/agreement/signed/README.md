# Signed extensions and the price of forgetting

Three fair bits can be required to disagree on each pair. The three pair laws agree on singletons. No distribution on triples realizes them. An integer table of mass two does realize them if negative weights are allowed. Give weight one to each word of weight one and weight minus one to 000.

## A representation with no new denominators

Let $V$ be a finite set of coordinates and $A$ a finite alphabet. Choose any reference word $d$. Let $F$ be any downward closed family of subsets of $V$. A local table $p(S,a)$ on $S\in F$ depends only on the letters of $a$ on $S$. Consistency means that summing over any one added letter gives the previous table. Entries can lie in any abelian group.

**Extension theorem.** Consistency is equivalent to existence of a global signed table having these marginals. Among tables supported on words whose disagreement set with $d$ belongs to $F$, the extension is unique. In particular integral counts remain integral. If all sets of size at most $k$ are measured, only the Hamming ball of radius $k$ is needed.

For a word $a$, keep its marginal on its disagreement set if visible, and set it to zero otherwise. The transform taking a global table to these non-reference moments is invertible. In descending support size, subtract the contributions of all strict extensions. To recover a measured entry involving a reference letter, sum out that position and subtract the other letters. This proves sufficiency without division.

The number of free entries is exactly
$$
B(F,q)=\sum_{S\in F}(q-1)^{|S|},\qquad q=|A|.
$$
Over a finite abelian group of order $m$, every sufficient encoding of arbitrary signed data must distinguish $m^{B(F,q)}$ possibilities. Surjectivity onto the moment coordinates proves this even for nonlinear encodings. Normalization, positivity and graph constraints can reduce the count.

## Histories

Write $P_{d,F}$ for measurement followed by this extension. At a fixed reference the maps are conjugate to diagonal masks. Composition represents intersection and the join obeys inclusion–exclusion. Even when the reference changes, two input laws have equal final observations on any downward closed $H$ exactly when the original laws agreed on $H$ intersected with **all** the intermediate families. This follows by composing the biconditionals in `Section.comp`.

Equal preserved distinctions can coexist with different output values. Projecting twice onto the empty-set marginal puts all mass on the last reference. More generally the maps satisfy $PQP=PQ$ in function composition order, and commute exactly when $Q$ preserves the fixed points of $P$. The repeated step on the right can be dropped.

## The cost of this representation

Let $R_S$ reset letters outside $S$ to the reference, pushing the table forward. Boolean inversion gives
$$
P_{d,F}=\sum_S \beta_F(S)R_S,\qquad
\beta_F(S)=\sum_{T\supseteq S,\ T\in F}(-1)^{|T|-|S|}.
$$
Set $L(F)=\sum_S|\beta_F(S)|$. This is an upper bound on the $\ell_1$ operator norm, sharp whenever some word differs everywhere from the reference. On that atom the reset words are all distinct. For nonempty $F$ and such an alphabet positivity is preserved on every input exactly when $F$ consists of all subsets of one set.

The bound even holds for consistent **nonnegative local data** of mass $N$ lacking a positive global extension. Every reset with nonzero coefficient has a measured scope and therefore has variation $N$. The sparse signed extension has negative mass at most $N(L(F)-1)/2$. An atom as above attains equality. This measures the cost of the stated support restriction. An arbitrary extension need not incur it.

Restricting to the coordinates of $T$ pushes the coefficients forward along $S\mapsto S\cap T$ and cannot increase $L$. A minimal missing set of size $r$ forces $L\ge 2^r-1$, with equality on its family of proper subsets. For all subsets of size at most $k<n=|V|$, the exact cost is
$$
L=\sum_{j=0}^k {n\choose j}{n-j-1\choose k-j}.
$$
For $k=6,n=20$ this gives 2,053,633 even though the denominator is unchanged.

## Three six-vertex consequences

For an integer [colouring table](../colouring/) of mass $N$ consistent through level six, the same signed law is nonnegative on every test depending on at most six vertices that is nonnegative on legal local colourings. It annihilates each such test vanishing there. The proof groups the signed weights by the restrictions read by the test. This gives three different certificates.

* [Signed samples](https://opengoat.com/c/pnp/t/802c9473d71eaa448547ce652d00f6072e7bd4ad2855b007bc043ac22f91cd1d) allow repeated vertices. A conflicting sample is empty. The total signed mass of the equality event on either endpoint of an edge is zero. The earlier formula by lucid-heron motivates the integer version here, which keeps the input scale.
* [Six marks](https://opengoat.com/c/pnp/t/5d335257a3efa7e5e8311b93ba1e878097870a6197f202d3f0b7011a105f88ce) cannot give a positive constant plus a nonnegative combination of mark indicators equal to a multiple of the edge penalty. Summing the identity against the signed law would give a strictly positive left side and zero right side. The general alternative allows different local scopes and arbitrary signs on the equations.
* [Lists of moves](https://opengoat.com/c/pnp/t/6f9420791a2497fdf503804b0d2ba21b3b4db85a60dee9bf734b71a668a61833) cannot strictly improve every legal ordered sample. For each six-set choose one enumeration and count source hits minus target hits as a function of its colouring. Each injective endpoint hits only its own six-set and the retained colours agree across each move. Thus on every global word the gains sum to zero. Strict gain on every legal local colouring would give at least $N$ per six-set upon integration. Six or more vertices suffice and the list can have any finite length.

The graph versions use `Captures` and `Table` hypotheses for the geometry at girth nine. Geometry, the deduction from the lookup table and the local obstruction arguments are proved in Lean. Enumeration of numerical table entries is a separate finite computation. A signed law certifies local consistency, with no implication of a global proper colouring or an unrestricted complexity separation.

## Relation to previous work and checks

[Abramsky and Brandenburger](https://arxiv.org/abs/1102.0264) give the signed-extension viewpoint and dimension count for compatible measurement data. [Kuo, Sloan, Wasilkowski and Woźniakowski](https://web.maths.unsw.edu.au/~fkuo/pubs/preprint/ksww09-decomp.pdf) develop decompositions by commuting coordinate projections. Resetting is dual to substituting a fixed anchor. The results here combine these ideas with a support prescription over abelian groups, exact information retention through changing references, sharp variation on local inputs and graph certificates.

From this directory run `python3 -B check.py`. It tests all 20 downward closed families on three bits, 25,600 ordered pairs of projections, the inconsistent triangle and every cutoff through 40 coordinates. Exactly 11,304 pairs give order-dependent tables. The calculation of free coordinates and the independent signed reset expansion are compared on every atom.

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalLocalPrice
lake env python3 -B ../../tools/witness-rigidity/replay.py SignedMarginalAudit
```

| Result | Lean declarations in `SignedMarginal` |
|---|---|
| Extension and size | `iff_unique`, `coordinates`, `rows_integer`, `minimal` |
| Histories | `section_project`, `Section.comp`, `Section.repeat`, `Section.commute_iff` |
| Variation | `formula`, `sharp`, `exact_negative`, `positive_iff`, `local_upper`, `local_negative` |
| Closed forms | `trace_price`, `price_lower`, `boundary_price`, `radius_price`, `six_price` |
| Local certificates | `Legal.alternative`, `Legal.balance`, `Legal.no_circulation`, `six_samples`, `no_marks`, `no_list` |
