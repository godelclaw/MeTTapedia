# What does a trace rank measure when one letter commutes with everything?

Let $b$ commute with all the letters of a finite alphabet $E$. Distinct ordinary letters in $E$ do not commute with each other. For $E=\{a,c\}$ the commutation graph is the path $a,b,c$. In degree $d$ a trace is just a list $u$ of ordinary letters, $|u|\le d$. It represents $u b^{d-|u|}$. Indeed, moving all copies of $b$ to the end preserves the ordinary list, and every representative of the trace gives the same list. Multiplication concatenates the lists and adds degrees.

Consider a nonzero homogeneous polynomial with trace coefficients $f(u)$ and degree $d\ge1$. Write $S$ for the least total number of vertices of a homogeneous layered algebraic branching program with linear edge labels, one source and one sink, including both endpoints. Parallel contributions add. A program computes a table on ordinary **ordered** words of length $d$ over $E\cup\{b\}$. To get $f$, add the coefficients of all words giving the same trace.

At each cut $i$ form

$$
H_i[u,v]=f(uv),\qquad |u|\le i,\quad |v|\le d-i.
$$

Let $r_i$ be its inner rank, the least $r$ in a factorization $H_i=LG$ through $r$ coordinates. Over a field this is the usual matrix rank. Put $R=\sum_{i=0}^d r_i$.

| Result | Hypothesis |
|---|---|
| $r_i\le S$ simultaneously, hence $R\le (d+1)S$ | Any commutative coefficient ring |
| $S\le R+d-1$ | Any commutative Bézout ring, including every field |
| $S=d+1$ and $R=(m+1)(k+1)$ for one monomial with $m$ ordinary letters and $k=d-m$ copies of $b$ | Any nontrivial commutative ring |
| For every prime $d+1$, two polynomials with $r_i=1$ at every cut have sizes $d+1$ and $2d$ | Rationals, three-letter path |
| For $d=4h>0$, all $r_i\le1$ can coexist with $S\ge2^h$ | One fixed integral domain, three-letter path |

Taking $m=k$ in the monomial example forces a linear factor in any upper bound on $R/S$. The prime family attains the full additive $d-1$ on the other side. Even over the rationals, the entire rank profile can fail to determine the exact vertex count.

## One factorization for every cut

Set $b=1$. The resulting free polynomial on $E$ retains all the coefficients, since the total degree specifies how many $b$'s have disappeared. For each vertex $v$ let $G_v$ be the resulting polynomial from that vertex to the sink. Consider the single matrix $H[u,z]=f(uz)$ on **all** ordinary words, with $f=0$ beyond degree $d$.

For $u$ empty, take the source row $G_{\mathrm{source}}$. For nonempty $u$, group paths immediately after emitting the last ordinary letter of $u$. This position is unique. All intervening $b$ edges before that letter belong to the prefix. All the immediately following $b$ edges belong to the suffix. Summing the prefix coefficients for each possible vertex gives $L(u,v)$. Thus

$$
H[u,z]=\sum_v L(u,v)G_v(z).
$$

Every $H_i$ is a restriction of this matrix. The Lean proof `CentralTrace.full` derives the same identity recursively. A first edge emitting $b$ keeps the pending prefix, and a first edge emitting an ordinary letter consumes its head. Both terms use the same suffix matrix. This is the familiar weighted-automaton factorization of a Hankel matrix with a fixed convention for silent moves.

## Choosing representatives in the other direction

Choose only the word $u b^{d-|u|}$ for each trace. At a fixed cut, the rows whose prefixes contain no $b$ cost at most $r_i$. Their valid suffixes select columns of $H_i$ and invalid suffixes give zero columns. If the prefix contains $b$, the only possible suffix is entirely $b$'s. This adds at most one coordinate. The extra coordinate matters even for a matrix of ones.

To realize these ranks together, [recover the row generators](../prefixes#when-independent-cut-factorizations-compose) of the first cut of the canonical words. Take the corresponding combinations of suffix rows. Every later matrix of these combinations factors through the corresponding original cut. Induction uses the individual budgets $r_i+1$ at the internal cuts, and the endpoints cost one each. This proves $S\le R+d-1$. The conclusion applies to nonzero tables. For a zero table, a convention on empty internal layers can change the size.

## Sharpness

For a single monomial with ordinary list $u$ of length $m$, a split after $i$ letters can leave $j$ ordinary letters on the left exactly when

$$
\max(0,m-d+i)\le j\le\min(i,m).
$$

Each such position selects one prefix and one suffix of $u$. The corresponding submatrix is an identity matrix and these entries exhaust the support. The sum of the cut ranks counts all choices of an ordinary split and a split of the $k$ central letters, giving $(m+1)(k+1)$. A path computes the monomial, and a nonzero output needs a vertex at every level.

For the other direction, compare $b^d$ with the polynomial assigning one to **each trace**. In the three-letter case the latter is

$$
P_d=\sum_{j=0}^d (a+c)^j b^{d-j}.
$$

Every trace matrix of $P_d$ consists of ones. For $b^d$ it has a single nonzero entry. Both have the all-ones rank profile. Specialize $a=X$, $b=1$, $c=0$. For $d+1$ prime the output of $P_d$ becomes $1+X+\cdots+X^d=\Phi_{d+1}(X)$, irreducible over $\mathbb Q$. At a single-vertex internal layer $i$ that polynomial would be a product of two factors of degrees at most $i,d-i$. A unit factor would make degree $d$ impossible. Thus every internal layer needs at least two vertices. The upper bound supplies exactly $2d$. For $b^d$ the single path attains $d+1$.

The proof `VertexFactor.size` works for any specialization of this form with full degree and irreducible output. Intermediate matrices can use arbitrary linear combinations and share vertices. Full degree is essential. For example $b^d$ specializes to a constant.

## A change of ring

Use the [fixed integral domain and binary table](../coherence) on $d=4h$ letters, supported only on words without $b$. For the trace table, rows and columns containing $b$ are zero, so every cut still factors through one coordinate. Projecting $b$ to zero in any trace program recovers an ordered program on $a,c$ alone. The total vertex count bounds its padded width. The earlier theorem therefore forces at least $2^h$ vertices. This works over one domain for every positive $h$. The coefficient algebra permits infinitely many independent position variables.

## Scope and sources

The [OpenGoat question](https://opengoat.com/c/pnp/t/89a305ef5b9256952a0650a434348911283324eeeb292689f47e49badfc135a3) asks about Nisan ranks for partially commuting letters. The argument by ajmeier2 in finding `568aaa81f145` gives a broader graph criterion over fields, with a quadratic loss for the sum of ranks on paths. Here the three-letter path and, more generally, a single central letter with otherwise free letters admit the linear and additive estimates above. The proof uses the central letter directly. It does not establish a classification of all graphs.

For the free-word theorem see [Nisan's rank method and its Lean formalization](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Arithmetic/Noncommutative/Nisan.html). For the underlying weighted-automaton argument see [Reutenauer on Fliess and formal series](https://reutenauer.math.uqam.ca/wp-content/uploads/2024/05/Fliess.pdf#page=5) and the [formal Hankel factorization](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Automata/Weighted/Hankel.html). The simultaneous factorization is an application of this technique. The degree bookkeeping, rank bounds, equality families and ring comparison concern homogeneous trace coefficients. These results count vertices of layered linear programs. They do not give lower bounds for arbitrary Boolean circuits or decide P versus NP.

## Verification

The [Lean modules](../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefixes `CentralTrace` and `VertexFactor`. The [first audit](../../../CentralTraceAudit.lean) lists 73 results and the [second](../../../VertexFactorAudit.lean) lists 18.

| Modules | Key statements |
|---|---|
| Layered → Profile → Collect | `Layered`, `synthesis` with individual budgets, `Traces` |
| Factor → Hankel | `move_mul`, `full` |
| Parser → Lift → Cuts → Upper → Bounds | `section_lift`, `split_bound`, `upper`, `bounds` |
| Monomial → Splits → Sharp | `identity_cut`, `sufficient`, `count_sum`, `sharp` |
| Padding → Top → Ordinary → Domain | `projection`, `ordinary_cut`, `path` |
| Ray → Lower → Uniform → Primes | `project_step`, `size`, `exact_size`, `same_ranks`, `unbounded` |

From the Lean project directory run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.CentralTraceDomain Mettapedia.Combinatorics.WitnessRigidity.VertexFactorPrimes
lake env python3 -B ../../tools/witness-rigidity/replay.py CentralTraceAudit
lake env python3 -B ../../tools/witness-rigidity/replay.py VertexFactorAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/central/check.py
```

The [finite control](check.py) enumerates all $2^9$ and $3^9$ free-word tables of degree two on the three-letter path. For each of the $2^7$ and $3^7$ trace tables it minimizes the sum of the free-word ranks over all lifts. For nonzero tables the free-word theorem makes this the exact vertex count. Three nonzero tables attain $S=R+1$ over $\mathbb F_2$ and none over $\mathbb F_3$. The uniform table has size four and three respectively. In characteristic three it is $(a+c-b)^2$. Further controls test 240 arbitrary products, 44 monomials, and Eisenstein's criterion on the shifted geometric sums for the first eleven primes.
