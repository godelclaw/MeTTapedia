# What an isolating index has to distinguish

Fix the [formula and graph setting](../shared/README.md#several-cuts-tolerate-a-linear-number-of-conflicts). Let $P$ denote independent inputs and $U$ inputs with at most $3v/8$ conflicting undirected edges. A test $w$ reports the truth value $R(x,w)$ of the encoded formula on that assignment. Assume the original successful indices distinguish $P$ from the complement of $U$. In particular no index successful anywhere in $P$ succeeds outside $U$.

## Count the distinctions within a filter

For a fixed column $F_k$, form a table with one row per pair $(x,z)$ where $x\in P$ succeeds at $k$ and $z\notin U$. A test in $F_k$ covers a row if its answers on that pair differ. Let $t_k$ be the minimum number of tests in $F_k$ covering every such row. The minimum exists since agreement throughout the column preserves success. The empty table has cost zero.

* These are the smallest fixed observations from the column that certify **all** its positive successes. The observations need only rule out forbidden inputs with the same answers.
* Each member of a minimum cover has a private pair. On the retained tests that pair differs in exactly this one answer. Hence $t_k$ is at most the number of different profiles in the column, even after identifying tests with complementary profiles. It can be much smaller.
* The cover may depend on the encoding. The original filter and its success rule stay fixed. For example, take the answers $10$ and $11$ on a legal and a forbidden input. The original column succeeds only on the legal input. Its minimum cover consists of the second bit alone. Used as a replacement column, that bit would succeed only on the forbidden input.

This is the classical separation problem underlying [relative reducts of decision tables](https://iip.tongji.edu.cn/2009INS_MDQ.pdf#page=1). Here the two sides can depend on the actual index, and the inputs in the gap impose no constraints. [Contrast](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Contrast.lean) recovers this separation problem as [Priced](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/Priced.lean) coverage at constant price on pairs. In this directory a core in Lean denotes one chosen minimum cover, with no assertion of uniqueness.

## One exceptional set for all successful indices

Use the distribution $\mu$ of independent inputs from the [recombination bound](../shared/README.md). Write $A$ for the bound on shared input bits and $c$ for the bound on the number of cut formulas per test. Suppose $Ej<v$ where $E=4\cdot 10^{15}$, and there are at most $2^\ell$ indices. Then
$$
\mu\{x:\ \exists k\text{ successful on }x,\ t_k\le h\}
 \le 2^{A+\ell+ch-j}.
$$
Thus outside one small exceptional set **every** successful index contains a large collection of tests with private pairs whenever the exponent is sufficiently negative. The private pairs can use different legal inputs. This gives no lower bound on the number of simultaneously accepting tests.

For the whole witness universe write $t_*$ for the cost of covering every pair in $P\times U^c$. If every legal input has a successful index, then $v\le E(A+ct_*)$, independently of the size of the list. [WitnessCutContrast](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutContrast.lean) proves both bounds.

## Arbitrary overlapping certificates

The common argument applies to events $E_i$ with fixed test sets $T_i$. For every legal $x$ in $E_i$, agreement with $x$ on $T_i$ must imply membership in $U$. All smaller sufficient sets contained in $T_i$ may be pooled. Their identities cost nothing since the donor exchange reproduces the answers on the whole pool.

A record has at most $A+c|T_i|$ bits. All legal inputs with the record can be recombined while staying in $U$. Each record has mass below $2^{-j}$. Hence for any nonnegative integer weights $b_i$,
$$
\mathbb E_\mu\Big[\sum_i b_i\,\mathbf{1}_{E_i}\Big]
 \le 2^{A-j}\sum_i b_i 2^{c|T_i|}.
$$
If the weight received by each input of interest is at least $m>0$, divide the right side by $m$ to bound its probability. [WitnessCutIncidence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/WitnessCutIncidence.lean) proves the counting form and the resulting bound when the sum on the right before multiplying by $2^{A-j}$ is at most $m2^\ell$. The fixed-column result uses weight one on the short columns.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.WitnessCutContrast
lake env python3 -B ../../tools/witness-rigidity/replay.py WitnessCutContrastAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/observations/contrasts.py
~~~

The control checks 1,048,576 combinations of a four-bit response table and a column. Of the cases with at least one legal success and no forbidden success, 131,416 require one test, 66,632 require two and 3,360 require three. It compares all answer collisions with the pair formulation and tests private pairs, duplicate profiles and reversal of success.

## The exact price of an adaptive transcript

Consider any set $H$ of possible Boolean oracles on a query space $Q$. For $x\in H$ and a finite set $S\subseteq Q$, let $b_x(S)$ be the largest length of a list $q_1,\ldots,q_m$ in $S$ such that at every $j$ some oracle $y_j\in H$ agrees with $x$ on the earlier queries but differs at $q_j$. This is the [centered eluder dimension](https://proceedings.mlr.press/v247/hanneke24a/hanneke24a.pdf#page=9) of the restricted class. The Boolean matrix picture appears in [Li, Kamath, Foster and Srebro](https://arxiv.org/abs/2104.06970).

The following result connects that dimension with coding and price-sensitive representation. A deterministic finite binary query tree may stop at any time, repeat queries and choose each new query using the previous answers. The support $S_x$ is the **set** of queries actually made. Assign nonnegative integer lengths $p(x,S)\le |S|$ on all legal pairs, even allowing dependence on unobserved values of $x$.

These three statements are equivalent.

1. For every tree and every finite choice of at most one legal representative per terminal transcript,
   $\sum_x 2^{-p(x,S_x)}\le 1$.
2. Every $x\in H$ and finite $S$ satisfy $p(x,S)\ge b_x(S)$.
3. For each such $x,S$, under **every** fixed natural-number pricing of the queries, each submenu of $S$ has a representative subfamily of size at most $p(x,S)$ preserving all budget tests. A continuation $y\in H$ accepts query $q$ exactly when $y(q)\ne x(q)$.

Thus a question about every adaptive order has a static answer in terms of every fixed price order. No probability distribution on $H$ is required. The coding condition is an inequality on lengths. It does not require that the permitted length can be computed from an observed path.

### Why these three statements agree

**From prices to sequences.** The disagreement entries at $(q_j,y_j)$ are ones and every earlier row is zero on $y_j$. The same triangle in reverse gives an eluder sequence. [EluderSequence](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EluderSequence.lean) applies the ordered private pattern equivalence in [PricedPatterns](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/PricedPatterns.lean), giving the equivalence of 2 and 3.

**From sequences to codes.** Split a unit mass equally whenever both children contain representatives. Send the entire mass to a forced child. On a given path the queries that really split mass form an eluder sequence, even if there are forced or repeated reads in between. If there are $f$ such splits, the path receives $2^{-f}$, at least the requested weight in 1. [EluderSplits](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EluderSplits.lean) proves a useful additional property. When $f>0$ all these queries also occur on a single other path, chosen on the other side of the final split. [EluderKraft](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EluderKraft.lean) proves the bound exactly over the rationals.

**From codes to sequences.** Fix $x,S$ and a sequence of length $m$. Query its coordinates in order, stopping immediately on the first deviation. On the continuing branch query the rest of $S$. Use the $m$ challengers and $x$ as representatives. The challengers contribute at least $\sum_{j=1}^m2^{-j}=1-2^{-m}$ because the $j$th used at most $j$ distinct queries. This is where the upper bound on the proposed prices matters. The remaining weight forces $p(x,S)\ge m$. [EluderComb](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EluderComb.lean) constructs the tree and [EluderExact](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/EluderExact.lean) proves both equivalences.

### A nonlinear dependency can invalidate a proposed discount

Let the possible replies be $(u,v,u\land v)$. The first two coordinates determine the third. Set the price of all three queries to two and leave every smaller set at its cardinality. Ask for the conjunction first and stop if it is true. Otherwise read both other bits. One transcript has weight $1/2$ and three have weight $1/4$, violating the bound. The centered dimension at $000$ on the full set is three. Even a free reconstruction rule at the end of a path need not give a valid price across stopping times.

~~~sh
lake build Mettapedia.Combinatorics.WitnessRigidity.EluderExact
lake env python3 -B ../../tools/witness-rigidity/replay.py EluderExactAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/isolation/observations/prices.py
~~~

For all 255 nonempty classes of three-bit words, the control maximizes the sum over all trees by comparing stopping with querying each unused bit. It checks all 220,320 class and support-price combinations, of which 10,081 pass, and 12,288 changes to one word and set at a time. It independently computes dimensions by scanning all orders of the set. Repeated queries can be dropped in this control because they are forced and leave the support unchanged.
