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
