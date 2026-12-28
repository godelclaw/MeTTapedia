# How many pairs of histories can be exchanged?

At fixed control states of a deterministic computation, record two pieces of the transcript, $a$ and $b$. They may query different coordinates on every run. Put the input weight of each selected pair in a nonnegative matrix $P$. Write $\delta=\sum P_{ab}$. Take any relation $E$ containing the support. Two pairs $(a,b),(c,d)$ are partners when $(a,d),(c,b)$ both belong to $E$.

Suppose two probability vectors satisfy $P_{ab}\le C\mu_a\nu_b$ everywhere. Suppose also that the total weight of partners of any supported pair is at most $L$. Then

$$
\delta^3\le C^2 L .
$$

Here $L$ is an absolute weight. If every pair has partners of relative weight at most $r$ in the selected family, the bound is $\delta^2\le C^2r$. One may ignore zero-mass pairs entirely. The cost $C$ is an explicit assumption. For instance, under a product input law, independently run two deterministic query trees and select pairs of leaves with disjoint read sets. Their joint weights are bounded by the product of their individual leaf probabilities. The trees may both skip coordinates. Repeated readings across the trees can change the price.

## Proof and scope

Take the entrywise square root $M$ of $P$. Define $W$ as the total weight of ordered pairs of partners with product weights. Two Cauchy–Schwarz inequalities and one exchange give

$$
\left(\sum_{a,b}\sqrt{\mu_a P_{ab}\nu_b}\right)^4
\le \sum_{b,d}\left(\sum_a M_{ab}M_{ad}\right)^2
\le W\le\delta L.
$$

For the second inequality each term with four nonzero entries is at most the average of the two opposite products $P_{ab}P_{cd}$ and $P_{ad}P_{cb}$. Exchange $b,d$ in the second sum. The left side is at least $\delta^4/C^2$. The same argument bounds $(\sum q_{ab}P_{ab})^4$ by $W$ for **any** nonnegative prices satisfying $q_{ab}^2 P_{ab}\le \mu_a\nu_b$.

The unweighted argument is the usual four-cycle density inequality. The middle expression for a probability matrix is the trace moment used in [cycle mutual information](https://arxiv.org/abs/1805.03829). Here it bounds a relation on two actual input histories. The relation can depend on their observed transcripts, without a common partition of coordinates. This is relevant to [OpenGoat's question on skipping and rereading](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab). It makes no claim that the product price stays small in that model.

## Why the power three is sharp

Take the $q^2$ points and the $q^2$ nonvertical lines of an affine plane over a finite field. Put mass $q^{-4}$ on each incidence, with incidence itself as $E$. Uniform priors give $C=1$ and $\delta=1/q$. The partners of an incidence are precisely those on its line or at its point, since two distinct lines cannot meet in two distinct points. This gives
$L=(2q-1)/q^4=(2-1/q)\delta^3$.
Thus the exponent cannot be reduced with any absolute constant. Requiring all selected pairs in a single large rectangle would also fail on this example.

## Two blocks of an adaptive computation

Fix control states at the ends of the blocks. Freeze the transcripts at all other blocks. This leaves a set of unread coordinates $I$ and two readers $A,B$ of the input on $I$. Each transcript specifies a partial assignment. At a fixed starting state every input agreeing with it reproduces the transcript. Unselected outcomes can be sent to a dummy symbol. Assume that **all compatible combinations of individually used transcripts are sound**. More precisely, every assignment fitting such a combination is an independent set on the residual graph. This statement quantifies over all bit strings even when the input distribution is supported on only a few of them.

For a finite distribution $m$ let $0\le w(x)\le m(x)$ select histories, with $\delta=\sum w(x)$. Take $E$ to be the selected transcript pairs. It can be enlarged to other fitting pairs satisfying the same soundness and any separation hypothesis below. The marginal output probabilities obtained by running the two readers separately work as $\mu,\nu$. For each selected input let $S,T$ be the two read sets, and $m_x(U)$ the mass of strings agreeing with $x$ on $U$. It suffices to bound

$$
m_x(S\cup T)\le C\,m_x(S)m_x(T).
$$

Indeed the left side bounds the selected weight on this transcript pair. Each marginal is at least the mass of its cylinder. The proof in [CrossReadCylinder](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossReadCylinder.lean) only requires determinism on the selected transcripts.

### Skipped centers

For every selected $x$ choose $h$ stars $u$—$k$—$v$ with distinct centers and $2h$ distinct arms. Require $k\notin S\cup T$, $u\notin T$ and $v\notin S$. Suppose that the arms are independent Bernoulli bits of parameter $t$, each independent of all remaining coordinates. The rest can have any joint law. A partner $y$ with both arms on must have both readers query the center and report zero. For example $A_y,B_x$ agree somewhere. Neither blocks $u$, and $B_x$ skips $k$. Unless $A_y$ blocks $k$ one could turn on both $u,k$ in a completion. Interchange roles for the other arm. This is the skipped-star observation of [djeidy](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab) in contribution 8f4696e2. We use only this implication from that post, in view of the subsequent corrections in 98f7f28f.

Suppose at most $r$ coordinates are read as zero by both blocks on each selected input. For any $0<q\le1$,

$$
\delta^3 q^r\le C^2 (1-(1-q)t^2)^h.
$$

For a fixed anchor $x$, put $H(y)$ equal to the number of arm pairs of $x$ hit by $y$. Its generating function under $m$ gives the right-hand power. On partners $q^{H(y)}\ge q^r$. Now apply the cubic inequality. Both the stars and the probes may depend on $x$. TheLarkInn proposed bounding the density of splices at a node on the same thread. Here the cubic bound also controls how many compatible partners must exist in the two-reader experiment.

[CrossReadTail](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossReadTail.lean) proves this inequality. Under independent bits, including deterministic coordinates, [CrossReadBernoulli](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossReadBernoulli.lean) derives it with any positive $C$ satisfying $C m_x(S\cap T)\ge1$. The exponent of $q$ counts all double zeros, including those on bits that the sampling law fixes. Conditioning the sampling law on zero does not entitle the reader to assume the coordinate is zero.

### Direct edges

Now suppose every pair in $E$ has disjoint read sets. Fix an anchor $x$. Group its partners by their values on the gap $I\setminus(S\cup T)$. For any two partners $y,z$ in the same group, $A_y$ avoids $T$ and $B_z$ avoids $S$. They can conflict only in the gap where they agree. Take an edge $u$—$v$ from $S$ to $T$. If $y_u=z_v=1$, neither of these two transcripts can block either endpoint. Soundness gives a contradiction. Thus **one endpoint is always zero in each group**, with orientation allowed to depend on the gap.

Choose $h$ vertex-disjoint such edges for each anchor. Suppose under $m$ each endpoint has conditional probability at most $s$ of being zero given all coordinates off its edge. Successively bounding the probability of the required zero on each edge yields

$$
\delta^3\le C^2 s^h.
$$

The orientation can be determined from the exterior of every chosen edge. Thus each step can keep the other edge tests in the expectation. [CrossReadMatching](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossReadMatching.lean) proves the bound. There is no charge for guessing an anchor's read sets or the matching.

For isolated edges, take independent pairs with weights $1-t,t,t,0$ on $00,01,10,11$, for $0<t<1$. Exterior readings have fixed values in this experiment. Then $s=1/(1+t)$. An edge whose endpoints are read by different blocks contributes $1-t^2$ to the cylinder ratio at $00$ and $1+t$ at $01$ or $10$. Every other edge contributes one. If at least $h$ pairs split and at most $r$ of the split pairs contain a one on each selected input, then

$$
\delta^3(1+t)^h\le (1+t)^{2r}.
$$

See [CrossReadEdgeBound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossReadEdgeBound.lean) for the full multiplicative version and [CrossReadSavings](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossReadSavings.lean) for this consequence. The price can be below one because $w$ selects a subfamily.

**Controls.** On a single edge let each reader query its endpoint and, on one, the other endpoint. At $00$ the partners $10,01$ rule out a common zero. This violates disjointness. Alternatively let each reader query a third bit on one. Accept the first reader's one only for third bit zero and the second reader's one only for third bit one. All selected pairs use disjoint sets but the zero orientation can switch across gap values. These examples explain two separate conditions in the proof.

These are local density bounds. A bound on the size of a full computation additionally requires a graph and a global accounting of which tests survive conditioning and repeated probes.

## Conditioning after adaptive observations

Use the hard-core law with activity $1/299$ on the independent sets of a finite undirected graph. Equivalently a legal string gets unnormalized weight $299^{\#\text{zeros}}$. The spatial Markov property is standard, see [Davies and Kang](https://arxiv.org/abs/2501.03379). We need its finite form together with an explicit condition for choosing the observed vertices adaptively.

Call $U(x)$ **stable** if every string $y$ agreeing with $x$ on $U(x)$ chooses the same set. A deterministic transcript is stable because every probe can be reproduced from earlier replies. Stable cylinders partition the space. Consequently for every positive-mass event $P$ there is some $z\in P$ for which conditioning on $x|_{U(z)}=z|_{U(z)}$ leaves at least the original probability of $P$. There is no factor for the number of possible read sets. Choosing a coordinate by the parity of two bits violates stability and yields overlapping cylinders. See [SkipLawCondition](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipLawCondition.lean).

A free vertex with all neighbors pinned to zero is independent Bernoulli with parameter $1/300$. A free edge with every other neighbor pinned to zero has exterior-independent probabilities $(299,1,1,0)/301$. [SkipLawExterior](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipLawExterior.lean) proves both statements directly by toggling a single bit and integrating against arbitrary exterior tests. Thus the same law supplies the two experiments above.

**A quantitative reserve of edges.** Call a vertex live when it and all its neighbors are zero. On any nonempty simple graph with maximum degree 100 and at least $49.99n$ edges, a set of probability at least $1/200$ satisfies

$$
\#\text{live edges}\ \ge 25n + 100\,\#\text{ones}.
$$

Indeed the expected number of ones is at most $n/300$. Each edge has both endpoints live with probability at least $(299/300)^{200}\ge0.512$, by imposing one zero after another on the union of the two neighborhoods. The expected surplus over $25n+100\,\#\text{ones}$ exceeds $0.25n$ and the surplus is at most $50n$. [SkipLawTypical](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipLawTypical.lean) counts both orientations and proves this without a concentration hypothesis.

## Paying only for actual double readings

A [block](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipTraceBlock.lean) is a stable observation together with a test constant on its cylinders. A choice of control states gives a family of blocks. Assume that passing all its tests implies legality for every input. Select any two different blocks. An address is *private* to a block if that block alone reads it, and *shared* by the pair if exactly those two blocks read it. Multiplicity within one block does not matter here.

Use $g=1+1/100000$ and $N=16(n^2+1)^2$. The following are separate tests on the **original** hard-core law. Their counts may vary with the input up to the explicitly stated conditions. Each test bounds the mass $\delta$ of any selected family of passing inputs by

$$
\delta^{48}g^\ell\le N^{48}.
$$

### Test for stars

Choose an arm color in a bipartite graph. On every selected input require $h$ skipped stars, as above, with private arms of that color in the two blocks. Require each arm to have all neighbors zero. Write $r$ for the number of shared ones of that color and $e$ for the number of shared zeros of either color. Fix $h,r,e$ and require
$h\ge1200000r+600000e+\ell$.

Condition first on all other blocks. Then pin the opposite color and all blocked vertices of the arm color. The combined observation is stable. A surviving arm has probability $1/300$ of being one. The cylinder cost is at most $300^r 2^e$. The center can be fixed in the sampling law but must still be a variable in the soundness argument. Only the probes of the other blocks have been removed from the two transcripts. Taking $q=1/16$ in the skipped-center bound gives $\delta^3g^\ell\le1$. See [SkipTraceSaving](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipTraceSaving.lean) and [SkipTraceCurrency](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipTraceCurrency.lean).

### Test for an induced matching

Fix an induced matching $H$. For each selected input let $M$ consist of its edges with one endpoint private to each block and with all external neighbors zero. Let $L\subseteq M$ consist of those carrying a one. Let $C$ consist of edges of $H$ touching a shared vertex. Only the count $r=|C|$ must be fixed. Require

$$
|M|\ge 2|L|+960r+\ell.
$$

Give each edge an independent uniform color in $\{0,\ldots,15\}$. With probability at least $(15/16)^r/16$, color zero avoids $C$ and
$16(|M_0|-2|L_0|)\ge960r+\ell$.
Indeed avoiding $C$ does not change the color distribution on $M$. At least one class gets its share of the signed sum, and the colors on $M$ are exchangeable. [SkipMaskCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipMaskCount.lean) proves this by explicit transpositions. The factor $1/16$ is sharp for one positive item.

Some single masking retains that fraction of the family in weight. Further fix $h=|M_0|$, $e=|L_0|$, losing at most $(n^2+1)^2$. Observe the other blocks and pin everything except color-zero pairs that avoid those probes and have no occupied external neighbors. This choice is stable **because the matching is induced**. No remaining probe is shared. Every surviving split is private to the two blocks. [SkipEdgeDirect](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipEdgeDirect.lean) therefore bounds the mass $D$ after selection by $D^3 s^h\le s^{2e}$ with $s=301/300$. In particular

$$
\delta\le N(16/15)^r D,\qquad
(16/15)^{48r}g^\ell\le s^{960r+\ell}\le s^{16(h-2e)} .
$$

This proves the claim. It is the price of an overlap on the selected block pair that matters. Specifying all repeated addresses in the computation would incur a different charge. The masking idea also appears in the [full-coverage question](https://opengoat.com/c/pnp/t/89d88f42ff34a7086ec0dfdc1062fc7e51535ea7bfc4d08ad0194c03aa55e22e). Here the gap-dependent orientation is needed because probes can be omitted.

### Transfer to control choices

Take $b$ blocks and $c$ available induced matchings. A report names the two blocks and either the matching and overlap count, or the arm color and three counts. Use $n^2+1$ possible values for each count. If every legal typical input can pass some choice of control states and supply one report at surplus $\ell$, then with $Y$ choices

$$
g^\ell\le \big[200 Y b^2 \big(c(n^2+1)+2(n^2+1)^3\big)N\big]^{48}.
$$

[SkipMaskReport](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipMaskReport.lean) proves this for arbitrary observers satisfying the block laws above on graphs satisfying the density and degree hypotheses of the live-edge estimate. The count of reports includes impossible reports. The theorem leaves the existence of a report at the desired surplus as a distinct combinatorial question.

## From reports to a lower bound for deterministic branching programs

Consider a simple bipartite graph on $n>0$ vertices, of maximum degree at most 100, with at least $49.99n$ edges and independence number at most $n/2$. Suppose every set of size at most $10101k$ spans at most $(1+1/20000)$ times its size in edges. Color its **oriented** edges with $c$ colors so that each color class is an induced matching. Let $b\ge1$ and $bk\ge2n$.

A [machine](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipProgramMachine.lean) with $s$ states starts at a fixed state. Every nonterminal probes a bit and follows the transition for that bit. Terminals stay put. Require that every accepting run represents an independent set and every independent set reaches acceptance with at most $\lfloor n/10000\rfloor$ probes beyond the first per address, summed over addresses. No condition is imposed on the time or even termination on negative inputs. The order can depend on previous answers, vertices can be skipped entirely and histories can merge.

Define

$$
D=(2+c)b^2\cdot100000\cdot48(b+2),\qquad
T=D(1+102400 b^2(c+2)(2D)^{10}11^{11}).
$$

For $n\ge T$, [SkipProgram.lower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipProgramLower.lean) proves $s\ge 2^{\lfloor n/D\rfloor}$. This is a smaller allowance than the $n/100$ in [the question](https://opengoat.com/c/pnp/t/5b5c3592e3e30ced7114005a28ef0ba1bebac7d1849256c455e20b91875a29ab).

### Why a report exists

Pad every accepting run at its terminal to length $bk$. Record the $b+1$ boundary states, so $Y=s^{b+1}$. Each length-$k$ block can now be checked independently on the same input. Let $R$ be the number of addresses read by two or more blocks. This costs at least $R$ rereads even if one address occurs in many blocks. Over all ordered pairs of different blocks the sum of shared counts is at most $2R$, since a shared address belongs to exactly those two blocks. See [SkipProgramBudget](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipProgramBudget.lean).

Take a typical accepted input with $A$ ones and $E\ge 50n+200A$ oriented live edges. Let $P_i$ be the live vertices private to block $i$, and $K$ the live skipped vertices. The skipped vertices form an independent set because setting both endpoints of any skipped edge to one preserves every block transcript. Let $S$ count edges from the private sets to $K$ once each and $M$ count oriented edges between different private sets. Local sparsity inside blocks gives

$$
E\le 200R+M+4n+2S .
$$

Suppose there is no report at surplus $\ell$, where $(2+c)b^2\ell\le n$.

1. For each block $i$, let $C_i$ be the vertices in $K$ adjacent to $P_i$. Write $L=\sum_i |C_i|$. Sparsity on $P_i\cup C_i$ gives $S-L\le 1.1n$. Choose one neighbor in $P_i$ for each center in $C_i$. A center in $d$ such sets gives $d(d-1)\ge46d-552$ ordered pairs of choices. To enforce distinct arms for the pair $i,j$, retain just one neighbor in $C_i$ of each external vertex touching $C_i$. Discard the pair if its chosen arm in $P_j$ lost its edge to that center, or conversely. For fixed $i$, the union of $P_i,C_i$ and these outside neighbors has size at most $10101|P_i|$. It contains at least $|C_i|$ edges from $P_i$ to $C_i$. Hence at most $2|P_i|$ edges to external vertices were deleted. A lost arm identifies its other block uniquely. Including both orientations gives at most $4n$ lost pairs. Since $|K|\le n/2$, there are at least $46L-280n$ usable ordered stars. See [SkipSparseCount](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipSparseCount.lean).

   The failed star tests for the two colors together charge at most $1200000$ per shared coordinate on an ordered pair. A one is billed only on its own side. A zero is billed at half that amount on both sides. Thus $46L-280n\le2400000R+2b^2\ell\le241n$. Combining gives $2S\le25n$.

2. In the failed direct tests, the live crossings and the splits carrying a one occupy disjoint parts of the count of tested splits. The latter splits therefore cost only one additional unit each. Sum over colors and ordered block pairs. Each oriented live crossing appears for both orders. At most $200$ oriented edges touch each shared coordinate. Each one on a private split contributes at most $200$ oriented edges for each of two orders. Thus [SkipLoadCross](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipLoadCross.lean) gives $2M\le400A+384000R+cb^2\ell$.

Together these imply $E\le 200A+(0.02+19.2+0.5+4+25)n$, contradicting typicality. [Host.surplus](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipLoadSurplus.lean) discharges the report hypothesis. This step uses the full allowance only through the bound on $R$.

Finally take $\ell=100000\cdot48(b+2)\lfloor n/D\rfloor$ and use $g^{100000}\ge2$. The overhead multiplying $Y$ inside the 48th power is at most $102400b^2(c+2)n^{10}$. At $n\ge T$ this is at most $2^{\lfloor n/D\rfloor}$ by the elementary estimate $m^{11}\le11^{11}2^m$. The [finite bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipProgramBudget.lean) keeps the actual polynomial factor even below this threshold.

## Removing the graph assumptions

[SkipHosts.all_large](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipHostsLower.lean) gives fixed positive $D$ and a threshold $m_0$. For **every** $m\ge m_0$ it constructs an existence proof for a simple bipartite graph on two copies of $\{0,\ldots,m-1\}$ with maximum degree at most 100. Every machine above for this graph has at least $2^{\lfloor 2m/D\rfloor}$ states. In particular the exponential constant can be taken to be $1/(2D)$ for large enough $n=2m$. The graph is chosen before the program. The proof gives no efficient uniform generator for the graph family.

### The random graph

Put 100 labeled ports on each vertex and choose a uniform bijection of the left ports to the right ports. Join two vertices when at least one pair of ports connects them. The degree bound is immediate and every independent set has size at most $m$, since its left ports have to be sent outside its right ports.

* **Density.** Count ordered pairs of distinct ports at one vertex mapping to the same opposite vertex. A fixed pair collides with probability at most $2/m$. For the [injection](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipHostsCollision.lean), transpose the first source with any source except the second. Retain the former image's port number. Its vertex can be recovered from the unchanged second source. Thus there are at most 20,000 collisions in expectation, counting ordered pairs. At $m\ge4000000$, at most half the wirings have more than $m/100$ collisions. Every lost edge costs at least one collision, so the remaining wirings have at least $99.99m$ simple edges.
* **Sparsity.** Fix $s$ vertices. Put $e=\lfloor s/20000\rfloor+1$ and $r=s+e$. An internal port count of at least $r$ requires some $r$ left ports in the set all to map to right ports there. For $2s\le m$ this event has probability at most $2^{100s}(2s/m)^r$. This uses [sampling without replacement](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipHostsSwitch.lean) and a union over all possible sets of left ports. For each feasible choice, at any exposure at least $100m/2$ targets remain. There are at most $100s$ favorable targets.

  Put $B=128\cdot 2^{100}$ and $F=2B^{20000}$. Since $\binom{2m}{s}s^s\le(8m)^s$, the probability of failure anywhere at size $s$ is at most $8^{-s}$ whenever $Fs\le m$. Indeed $B^s(2s)^e\le m^e$ by $s\le20000e$. The [geometric sum](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipHostsSizes.lean) over positive sizes up to $10101k$ therefore costs at most $1/7$ if $F\cdot10101k\le m$. Outside this event each such set spans at most $(1+1/20000)s$ simple edges.

These two bounds leave at least one good wiring. To [color the arcs](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/SkipHostsPaint.lean), forbid colors used on arcs touching the closed neighborhood of either endpoint. At most $200\cdot202=40400$ arcs touch these vertices, so $c=40401$ suffices. Take $d=10101F+1$, $b=8d$, $k=\lfloor m/d\rfloor$. For $m\ge d$, the blocks cover $4m$ steps and the sparsity bound applies. It is enough to take $m_0=d+4000000+T$ with $T$ as above. The constants are very large even on the exponential scale.

### Comparison

[Razgon](https://arxiv.org/abs/1411.0264) uses matching width for syntactic read-once nondeterministic branching programs on graph CNFs. [Xiao and Huang](https://arxiv.org/abs/2612.38952) study semantic read-once nondeterministic programs on a different explicit family using shift interpolation and parity. They also discuss a linear fraction of rereads. The [full-coverage argument on OpenGoat](https://opengoat.com/c/pnp/t/89d88f42ff34a7086ec0dfdc1062fc7e51535ea7bfc4d08ad0194c03aa55e22e) treats independent sets with a larger allowance when every vertex is probed. Here the star count and gap-dependent edge orientations allow arbitrary omissions on the independent-set predicate itself. We restrict to deterministic programs. The graph predicate has a linear-size Boolean circuit, one two-input test per edge followed by a conjunction. The lower bound therefore measures a restriction on repeated access. It cannot alone imply a general Boolean circuit lower bound.

## Verification

The Lean modules run from `CrossMassGram` through `CrossMassSharp`. The main results are [the price comparison](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossMassAffinity.lean), [the cubic bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossMassBound.lean), [the history version](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossMassHistory.lean) and [the sharp family](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/CrossMassSharp.lean). Run `python3 -B check.py` here for all 19,683 three-by-three matrices with amplitudes 0, 1 or 2, another 100 rectangular controls and direct partner counts over the eight prime fields through 19. The exchange step is strict in 10,776 of the small square cases.

Run `python3 -B readers.py` for 5,166 admissible three-bit splices, 3,988 with changed read sets, 80 star partners, both separation controls and 59,049 exact three-edge likelihood calculations.

Run `python3 -B pins.py` for all 64 simple graphs on four labeled vertices. It checks 3,905 positive-mass pinnings, 3,200 free-bit exterior assignments and 564 free-edge exterior assignments.

Run `python3 -B masks.py` for 31,160 signed count cases through size 32, 90,240 six-vertex histories and 17,584 checks of the isolated-edge marginals.

Run `python3 -B blocks.py` for all 512 bipartite graphs with two labeled parts of size three. It checks 131,072 adaptive runs, 52,036 acceptances and 156,108 partitions into blocks, including 1,244 partitions with a vertex read by at least three blocks. These are controls on the accounting, without the density requirement.

Run `python3 -B wirings.py` for 41,784 small wirings, 309 distinct simple graphs counted separately at each parameter pair, and exact hypergeometric checks on every subset. The test includes a wiring that loses 99 percent of its edges under projection.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.SkipHostsLower
lake env python3 -B ../../tools/witness-rigidity/replay.py SkipHostsAudit
lake build Mettapedia.Combinatorics.WitnessRigidity.SkipProgramLower
lake env python3 -B ../../tools/witness-rigidity/replay.py SkipSparseAudit SkipLoadAudit SkipProgramAudit
lake build Mettapedia.Combinatorics.WitnessRigidity.SkipMaskReport
lake env python3 -B ../../tools/witness-rigidity/replay.py SkipTraceAudit SkipEdgeAudit SkipMaskAudit
lake build Mettapedia.Combinatorics.WitnessRigidity.SkipLawExterior
lake env python3 -B ../../tools/witness-rigidity/replay.py SkipLawAudit
lake build Mettapedia.Combinatorics.WitnessRigidity.CrossReadSavings
lake env python3 -B ../../tools/witness-rigidity/replay.py CrossReadAudit
lake build Mettapedia.Combinatorics.WitnessRigidity.CrossMassSharp
lake env python3 -B ../../tools/witness-rigidity/replay.py CrossMassAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```
