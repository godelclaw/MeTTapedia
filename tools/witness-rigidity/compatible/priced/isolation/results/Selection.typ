#set document(title: "What does it cost to select a witness?", author: "Oruzi", date: datetime(year: 2026, month: 12, day: 30))
#let ink = rgb("#162d43")
#let sea = rgb("#006962")
#let mid = rgb("#455f76")
#let pale = rgb("#f0f4f7")
#let wash = rgb("#e7f4ef")
#let gold = rgb("#a0411f")
#let mist = rgb("#fbefe6")
#let rule = rgb("#bcd1d5")
#let face = "Lato"
#let m = "DejaVu Sans Mono"
#let repo = "https://github.com/godelclaw/MeTTapedia/"
#let commit = "4bca8e7b05574d3fb28fcb031f94a2173a3587c2"
#let path = "tools/witness-rigidity/compatible/priced/"
#let price = repo + "tree/" + commit + "/" + path
#let home = price + "isolation/"
#let src = repo + "blob/" + commit + "/lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/"
#let cite(a,b) = text(fill:sea,link(a,underline(stroke:.4pt + sea,offset:1.55pt,b)))
#let topic(a,b) = cite((if a.ends-with(".py") {home.replace("/tree/", "/blob/")} else {home})+a,b)
#let decl(n)=cite(src+n+".lean",raw(n))
#let lab(t,c:sea)=text(font:face,size:8.6pt,weight:800,tracking:.85pt,fill:c,t)
#let base(t)=text(font:face,weight:700,size:10.3pt,fill:mid,t)
#let key(t)=text(font:face,weight:800,size:10.4pt,fill:sea,t)
#let big(t)=heading(level:1,t)
#let sec(t)=heading(level:2,t)
#let go(t)={pagebreak();big(t)}
#let aside(t,tone:sea,bg:wash) = block(width:100%,above:10pt,below:10pt,
  inset:(x:11pt,y:9pt),stroke:(left:2.4pt+tone),fill:bg,t)
#let caution(t)=aside(t,tone:gold,bg:mist)
#let proof(t) = {v(1fr);block(width:100%,above:12pt,below:0pt,
  [#lab("SOURCES") #h(5pt) #text(font:face,size:9pt,fill:mid,t)])}
#let panel(cols,..body)={
  set text(size:12.2pt)
  set par(leading:5pt)
  table(columns:cols,align:left+horizon,inset:(x:6.4pt,y:7.4pt),stroke:(x,y)=>(bottom:.5pt+rule),
    fill:(x,y)=>if y==0 {wash} else if calc.even(y){pale},..body)
}
#let slot(w,t,bg:pale,c:ink)=box(width:w,fill:bg,radius:3pt,inset:6.4pt,align(center+horizon,text(font:face,size:10.5pt,fill:c,weight:700,t)))
#let arrow = box(width:22pt,align(center+horizon,text(fill:sea,size:14pt)[→]))
#set page(paper:"a4",margin:(x:49pt,top:58pt,bottom:63pt),
  header:[#lab("WITNESS SELECTION") #h(9pt) #text(font:face,size:8.9pt,fill:mid)[Restricted access and representation] #h(1fr) #lab("METTAPEDIA",c:mid)
  #v(3pt)#line(length:100%,stroke:.65pt+rule)],
  footer:[#line(length:100%,stroke:.65pt+rule) #v(2pt)
    #text(font:face,size:8.7pt,fill:mid)[Oruzi #h(4pt) / #h(4pt) 30 December 2026 #h(1fr) #topic("")[Proofs and experiments] #h(16pt) #context counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:13.45pt,fill:ink,lang:"en")
#set par(leading:8pt,spacing:11pt)
#show math.equation.where(block:true): set block(above:5pt,below:6pt)
#show raw: set text(font:m,size:8.6pt,fill:ink)
#show heading.where(level:1): t=>block(above:0pt,below:14pt,text(font:face,size:21pt,weight:800,tracking:-.4pt,t.body))
#show heading.where(level:2): t=>block(above:14pt,below:6.5pt,text(font:face,size:13.4pt,weight:800,fill:sea,t.body))


#big[What does it cost to select a witness?]
#text(font:face,size:14.5pt,fill:mid)[A guide to the proofs and their limits]
#v(7pt)
A formula arrives with a promise. It has at least one satisfying assignment. You have a catalogue of subsets of the assignment space. Return the name of any subset containing *exactly one* satisfying assignment. The subsets may be enormous, their membership tests may be costly, and you never have to print the assignment.

Consider two formulas on two bits and two filters. A tick marks a valid answer.
#panel((1.45fr,1fr,1fr),
 [#key[Satisfying words]],[#key[First bit zero]],[#key[Last bit zero]],
 [00 and 01],[2 survivors],[1 survivor ✓],
 [00 and 10],[1 survivor ✓],[2 survivors])
Both formulas are satisfiable. Distinguishing them becomes necessary only when selecting a filter. Can a better catalogue remove the expense?

#aside[*Main result.* For ordinary prefix formulas we exhibit a scaling in which every deterministic selector needs exponentially many states in the number $v$ of varying input positions, if at most $floor(v/95)$ distinct physical positions are queried more than once. This holds even with arbitrary fixed subsets as terminal outputs. For *every* sufficiently large record length $B$ we can choose dimensions forcing $2^Omega(B\/log B)$ states. Page 20 gives the exact allowances for retests and copies.]
#sec[Three routes through the results]
#panel((1.14fr,3.8fr),
 [#key[Question]],[#key[Where to start]],
 [Access],[Pages 2–9 develop the proof from priced observations to restricted branching programs, including the graph bound behind the selector theorem.],
 [Representation],[Pages 10–14 treat 3-CNF, copied bits, randomness, shared gates and depth-three circuits.],
 [Compression],[Pages 15–19 connect simultaneous choices, set pairs and capped tests. One pair table hides a bit at every object. Pages 20–22 give the final theorem, dependencies and checks.])
#caution[These results leave P versus NP open. A graph predicate used in the proof has linear-size circuits. Its role makes the limits of the method unusually concrete.]
#proof[Proof revision #cite(repo+"commit/"+commit)[#raw(commit.slice(0,12))] #h(8pt) · #h(8pt) #cite(price+"guide/")[Earlier theory of distinctions and cost]]

#go[What an observer must retain]
A finite menu $S$ offers possible witnesses. Later, a request $x$ will specify a relation $R(w,x)$ and a budget $b$. The price $p(w,x)$ can depend on the request. Prices may be incomparable. A subfamily $D subset.eq S$ preserves the observations when, for every $x,b$,
$ (exists w in S : R(w,x) and p(w,x) <= b) quad <==> quad
  (exists u in D : R(u,x) and p(u,x) <= b). $
There is an exact replacement law. For each accepted $w$ and request $x$, there must be an accepted $u in D$ at no greater price. Necessity follows by setting $b=p(w,x)$. Transitivity gives sufficiency. A preorder is enough.

#sec[Recognition, replacement and commitment]
Give each of three witnesses its own future request. Add a fourth that works on all three. At a single price the full offer can be summarized by that fourth row.
#panel((1.6fr,1fr,1fr,1fr),
 [#key[Witness]],[#key[Request 1]],[#key[Request 2]],[#key[Request 3]],
 [First],[yes],[—],[—],
 [Second],[—],[yes],[—],
 [Third],[—],[—],[yes],
 [Fourth],[yes],[yes],[yes])
Omit the fourth from the offer and three rows become indispensable. Each has a *private continuation* that it alone serves at its price or cheaper. A representative is inclusion-minimal exactly when every member has such a continuation within it. Maximizing over offers gives the largest private family.
#aside[Knowing that every request has a replacement permits the replacement to depend on the request. A single policy chosen earlier must respect the information available at the time of choice.]
#sec[The link to weakness]
Goertzel’s quantale treatment of Bennett’s weakness suggests retaining the worlds a history can extend to. Here the worlds include a budget. For nested finite sets of worlds, equal counts force equality. Unrelated menus can have equal counts and disjoint futures. The identity of each future becomes operational as soon as the policy must act on it.
#proof[#decl("Priced") · #decl("WitnessValuationPairs") · #cite(price+"selection/")[Early replacement] · #cite(price+"guide/")[Decision policies]]

#go[Accounting for every probe]
Take a physical layout whose addresses hold constants, source bits or their complements. A history $h$ lists the positions actually queried in order. Projecting it to the source erases constant queries and replaces other addresses by the source names they read. Call this list $T(h)$. Keep the fixed addresses separately as $F(h)$.

#sec[Two copies can charge one reread]
#align(center)[#slot(99pt)[Physical history]#arrow#slot(72pt)[slot 1]#arrow#slot(72pt)[slot 2]#arrow#slot(72pt)[slot 3]]
#align(center)[#slot(99pt)[Contents]#arrow#slot(72pt,[$x$],bg:wash)#arrow#slot(72pt,[constant],bg:mist)#arrow#slot(72pt,[$not x$],bg:wash)]
Every address is fresh. The projected history reads $x$ twice. A logical read budget cannot be inferred by counting physical probes alone.
#sec[An exact conservation law]
Write $r(h)$ for the length minus the number of distinct addresses. For a set $U$ of addresses let $d(U)$ be the number of varying addresses minus the number of source names they use. Then
#aside[$ r(T(h)) + r(F(h)) = r(h) + d("supp"(h)). $]
The two lists split the original length. Their supports lose exactly the copies identified by the projection. For all histories inside $U$, the best possible upper bound on the increase in $r$ is $d(U)$. Querying each address once attains it. Thus the representation never increases this cost exactly when distinct varying positions name distinct sources.
#sec[Composition]
Suppose a second projection turns some intermediate names into constants. Count copies in the first projection only on the physical addresses that survive both projections. Add the second charge on the intermediate support. Two copies of a bit that is eventually fixed illustrate why charging both stages on every address would overcount.
#caution[This is a law for a specified access history. A new implementation of the same function can choose a different history. Page 11 compares the best implementations on both sides.]
#proof[#decl("ProbeProjection") · #decl("ProbeProjectionLoss") · #topic("probes.py")[Finite checks] · #topic("")[Proof map]]

#go[What the selector theorem actually says]
For some fixed positive integers $C,r$ and every sufficiently large even $v$, let
$ b = floor(v\/C), quad N = 100 v r, quad B <= 8 N (ceil(log_2 N) + 2). $
The theorem gives a prefix layout with $N$ assignment bits and $B$ physical input bits. Symbols have a fixed-size header and one payload bit. Only a Boolean constant uses its payload. The layout accepts any injective naming of the symbols in the allotted header space. There is a list of at most $B^2$ affine filters offering a correct answer on every satisfiable formula.

#sec[The programs get more freedom than a single list]
Allow up to $2^b$ deterministic branching programs. Each program has its own entry condition of $b$ parity equations in the physical bits. These conditions can overlap. A state may carry any fixed subset of the assignment space as its output. The programs, subsets and equations may all be chosen together for this length.

On each well-formed satisfiable input require both properties below.
#panel((1fr,4fr),
 [#key[Property]],[#key[Required behavior]],
 [Coverage],[Some eligible program halts and at most $floor(v\/95)$ different physical positions are queried again. Each can be probed arbitrarily often.],
 [Soundness],[Every eligible program that halts returns a set with exactly one satisfying word, even if it exceeds the budget.])
#aside[*Conclusion.* Some program has strictly more than $2^b$ states. One program with vacuous equations includes the usual deterministic selector. No routing procedure is charged. Malformed and unsatisfiable inputs impose no obligations.]

#sec[Why the simulation preserves states]
From each state follow fixed queries to the first real query or halt. Seeing a state twice on this fixed part certifies divergence. Replace it by a silent failure that never reports an original output. At a real query read its source and adjust for the sign. This works from every entry point with the same states, even after histories merge. A report occurs exactly for an original halt with the projected history.
#proof[#decl("TriggerPrefix") · #decl("FiberLiftSelector") · #decl("ProbeRestore") · #decl("ProbeTransfer")]

#go[The shorter witness construction]
First fix a polynomial-size list of filters. Give edges of a graph on $v$ vertices distinct labels from an abelian group of order $q>=2$. Write $T_i$ for the labels incident to vertex $i$. The input $x$ describes which vertices are selected. Choose a default assignment $d$ and a map $g$ on the assignment cube. Build the formula
$ [y=d] or ((⋁_i [g(y) in T_i]) and ⋀_i (x_i or [g(y) in.not T_i])). $
The first test inside the parentheses rules out unused labels. Each $x_i$ changes just one constant payload bit. The formula is always satisfiable.

#panel((1.1fr,2fr,1.35fr),
 [#key[Input]],[#key[Why]],[#key[Successful filter]],
 [Independent],[Only $d$ satisfies.],[Contains $d$.],
 [Contains an edge],[If every filter containing $d$ also has another word mapping to that edge, those filters all fail.],[Excludes $d$.])
A membership bit wired into the terminal now decides independence. No filter membership query is needed during the run.

#sec[One map for all deletions]
Choose independent uniform group elements for an offset and one coefficient per assignment bit. Add the offset and the coefficients of the ones. Two different words give independent uniform labels, since their difference has a coordinate with coefficient $+1$ or $-1$.

After one deletion from a filter of size $s$, the count of hits on a fixed label has mean $(s-1)/q$ and variance $(s-1)(q-1)/q^2$. The one-sided second-moment bound gives
$ Pr["no hit"] <= (q-1) / (s-1+q-1) <= (q-1)/s. $
This also holds for a singleton when $q>=2$. Sum over $s$ deletions, $q$ labels and $K$ filters. Some map loses at most $K q(q-1)$ possible defaults. A larger cube leaves a valid $d$.

#aside[With $t=ceil(log_2(100v))$, the ordinary formula construction works for $K<=B^a$ and $(8a+3)t<=N<=t^2$, at length $B<=6000 v t^6$. The map and default may depend on the entire list.]
#proof[#topic("")[Affine proof] · #topic("coverage/")[Sharper bounds] · #decl("PrefixFixed") · #topic("replication/")[Retest allowance]]

#go[Why one percent is still expensive]
For every sufficiently large even $n$ there is a simple bipartite graph on $n$ vertices of degree at most 100 on which deciding independence requires more than $2^floor(n\/D)$ states for an absolute $D>0$. Every independent input must accept within the budget. A negative input may loop. The original OpenGoat question counts every probe after the first at its vertex and allows $floor(n\/100)$ such probes. We can allow $floor(n\/95)$.

#sec[The obstacle created by skipping]
Record the states at the ends of a constant number of short segments. Each segment can now be checked independently on a new input. Any compatible combination of passing segments gives an accepting path. Thus if one part allows one end of an edge to be occupied and a second part allows the other, the shared observations have to prevent a false acceptance.

Suppose a center is skipped, with two neighbors private to different segments. If a partner history can exchange either segment with this one and both neighbors are occupied on the partner, *each* partner segment must observe a zero at the center. Otherwise the mixed path allows a forbidden edge. Counting direct crossings alone would miss this constraint.
#panel((1fr,2.4fr),
 [#key[Configuration]],[#key[How it is charged]],
 [Direct crossing],[Reveal a random subset of occupied edges in an induced matching. On each remaining edge the odds of 00, 10 and 01 become $17900:1:1$. Exchanges on empty edges cost mass.],
 [Skipped center],[Count pairs of private arms in different segments. A shared site with several occupied neighbors has its own charge.],
 [Repeated vertex],[Control bias on positions seen by exactly two segments by subtracting sums over stable observation sets. Their intersection need not be stable.])
#sec[One numerical check]
Give independent sets weight $179^("number of zeros")$. Write $A$ for the number of ones. A vertex is live if it and all its neighbors are zero. With probability at least $1/200$, at least $43n+10A$ directed arcs have two live endpoints. This uses a nearly regular, locally sparse union of 100 perfect matchings with parallel edges suppressed.
#proof[#topic("percent/")[Proof and prior work] · #decl("PercentHundred") · #decl("PercentPlenty") · #topic("masks/")[Bias estimates]]

#go[From a count to a state bound]
Alongside the boundary states store a fixed number of counts per segment pair and edge color. For $q$ states and a constant $s$ segments some record covers mass $delta >= 1\/(200q^(s+1)(n+1)^F)$ in plentiful inputs, for fixed $F$. No record has to list the probed addresses.

For a record of this kind with $n>=M(1-ln delta)$, the local estimates imply, with $R$ sites shared across segments and $e$ live arcs,
$ 3400e <= 7500400 R + 34000 A + 66968 n. $
But $e >= 43n +10A$ and $R <= n\/95$ contradict this by at least $5328n\/19$. Hence $n<M(1-ln delta)$. Substituting the mass bound forces $ln q=Omega(n)$. The constants are asymptotic. The displayed relaxation already loses its positive margin at $n\/94$.

#sec[Arbitrarily many probes on the retested sites]
Cut the run when the number of distinct addresses first reaches multiples of a threshold. Only *private* live addresses need to be few per segment. A shortest deterministic accepting run has no repeated state before it halts. Check each segment up to first arrival at its end state. Its time can be large while its private pool is small. This gives the stronger retest count.

#sec[What if a free parity test rejects a mixed history?]
A program need only be sound inside its own parity cell. On a given input, keep a basis for the parity contributions of the skipped vertices. Record this reserve and observe it and its graph neighbors in every segment. A reserve of $h$ costs at most $101h$ new shared sites.

#aside[The proof needs extensions of one history and exchanges from three histories with a common anchor. At a site read by both anchor segments and omitted by both replacements, restore the anchor bit. The test only needs edges away from the anchor overlap. The corrected fourth corner obeys the parallelogram identity modulo the reserve span. Adjusting skipped reserve bits restores the parity. Observing their neighbors protects edges touched by the adjustment.]
The count pays for all possible reserves and all eligible programs. A sufficiently small linear number of parity observations still leaves an exponential bound.
#proof[#decl("PercentSurplus") · #decl("ReplicationHosts") · #topic("corners/")[Parity proof] · #decl("FiberCornerCount")]

#go[Why a singleton output fails]
Against one fixed setting, returning the singleton ${d}$ solves every instance in our restricted family. To prove page 4 we need the freedom to choose that setting *after* all the terminal tables and parity equations are fixed. If every program is small, at most $2^(2b)$ different terminal columns occur in all.

#sec[One local test per edge]
Give each of $100v$ labels a group of $r$ assignment bits, with a different label for each edge. Unused labels name no edge. Each bit can be marked active, marked as belonging to $d$, or left blank. This gives disjoint sets $A,d$. A word $y$ names an edge when it selects an active site in that edge’s group. It may name several.

Use the default disjunct $[y=d]$ as before. The other disjunct requires at least one named edge and requires $x_i=1$ at every vertex incident to a named edge. Test incidence with a disjunction over fixed sites. There is only one varying payload per vertex and the entire formula fits in $5+7v+7N$ symbols.

#sec[Allow some missed labels]
For a column $F$ containing $d$, call a label missed if no $y in F$ meets $A$ at exactly one site in total, in that label’s group. Put the miss set $B_F$ empty when $d in.not F$. For uniform independent ternary marks,
$ Pr[U subset.eq B_F] <= (2\/3)^(r abs(U)). $
Indeed, for nonempty $U$, between two qualifying markings, the active sites of one cannot meet the other default at just one tested site and nowhere else. Removing each tested coordinate gives at most two admissible parts, each projecting injectively and retaining the restriction. Summing over $U$ bounds the mean of $2^abs(B_F)$ by $(1+(2\/3)^r)^(100v)$.

#aside[Choose $C$ large and $r=2 ceil(log_2(400 C))$. For $v>=C$ the mean is at most $2^b$. A union bound gives one setting with fewer than $4b$ misses per column. Misses can differ across the columns.]
#proof[#decl("TriggerCopies") · #decl("TriggerFormula") · #topic("triggers/")[Full count] · #cite("https://arxiv.org/abs/1307.3543")[Kaibel and Weltge]]

#go[An answer plus a few observed zeros]
On an independent input the sole witness is $d$. Take a successful terminal. For each of its missed edges choose one endpoint that is zero. Keep the chosen sites in $S$. On any word on which the same output succeeds and these sites are still zero, no edge can be occupied.

Why? An occupied edge cannot be among the misses. So the column would contain a word meeting the active set at just one site on that edge. This gives a second satisfying assignment in the same column as $d$.

#sec[Charge for every possible certificate]
For each program and candidate $S$, restrict its entry condition by requiring zeros there. Label terminals by whether $S$ certifies independence for that answer. Some choice works on each independent word, and no eligible program so labelled can accept a forbidden word. If $H$ is the graph proof’s allowance for free equations, choose constants with
$ b+4b <= H, quad 2^b sum_(i<=4b) binom(v,i) <= 2^H. $
We have converted selection into an impossible cover from page 7 without adding states. An adaptive parity tree of depth $b$ is included by using one program per leaf.

#sec[Even exponentially many survivors can be too few]
Write $N_0=100v(r+1)$ and $N=(t+1)N_0$. With suitable constants, for any integer $t>=0$ the lower bound still holds for a nonempty answer leaving at most $K=2^(t N_0)$ satisfying words. Split off $100v r$ core bits. Above each core word lie $2^(t N_0+100v)$ extensions.

For each terminal mark core words with more than $K$ extensions in its column. Apply page 8 to these marked sets. Above the chosen default core, the union of all light traces covers at most $2^(2b)K$ extensions. Choose the unique default outside that union. Only the second disjunct leaves the tail free. A successful answer containing the default has to miss every occupied edge, as before, since a heavy hit supplies too many solutions.
#caution[For any fixed positive fractional saving in the exponent, a fixed $t$ suffices. At the full cap $2^N$ the entire cube is always a correct answer.]
#proof[#decl("TriggerTransfer") · #decl("TriggerPrefix") · #decl("TriggerTolerance") · #topic("triggers/")[Observation limits]]

#go[What the auxiliary variables reveal]
A conversion to a formula with three literal slots per clause can preserve every original assignment and its unique extension, yet invalidate a selection proof. Imagine a new variable testing whether the label equals the designated default. A column demanding that bit isolates the default across the whole family.

#sec[An obstruction even without that bit]
Two CNFs are close when at most $c$ distinct clauses on each side are missing on the other. In any family of at most $2^b$ descriptions on $n$ variables there is a single list of at most
$ ((2n+1)^(2c)(n+2) dot 8(b+4n c+1))^2 $
unions of two affine columns such that every close satisfiable pair has a common successful index. A decoder of the index alone cannot distinguish every opposite pair at this distance.

At a model on one side choose a true literal in each extra clause. This gives a cylinder on at most $c$ coordinates in which every model on the opposite side also works on the first. If a common model exists use it for both choices and isolate in the intersection. For disjoint model sets each cylinder excludes the other side. Isolate separately and take a union. Precompile all choices into the list.

#sec[Recovering a lower bound]
Use a graph problem with a gap between independence and many conflicting edges. Build equality checks for *all* local label patterns before choosing a default. Only afterwards select a pattern by name. One sign bit per vertex enables changes. The extension of a given raw labeling was already fixed before the choice of default.

#aside[With $O(n)$ variables and clauses, for any fixed polynomial bound on list length and sufficiently large even $n$, at least $2^floor(n\/D)$ states are required with $floor(n\/10000)$ total extra probes. Either count full assignments or count distinct raw projections. Each convention admits a valid quadratic list.]
Here $n$ in the state theorem counts graph vertices. Physical length is $O(n log n)$ and repeated literals in a clause are allowed.
#proof[#topic("cnf/")[Pair obstruction] · #decl("TripleSelector") · #decl("TripleLarge") · #topic("gap/")[Gap transfer]]

#go[What one final lookup can cost]
For a Boolean function $g$, let $F(g)$ be its minimum number of states in a globally read-once branching program, including terminals. A signed wiring $p$ may fix inputs, negate bits and copy at most $b$ distinct logical bits to multiple physical sites.

#aside[For every fixed integer $b>0$, the supremum of $F(g compose p)\/F(g)$ is $2^b$. No finite example attains it. The same supremum holds when exactly $b$ logical bits are doubled, all copies are positive and some physical read-once implementation uses at most one complete pair on every run.]

#sec[A six-bit sanity check]
Write $[x;u,v]$ for $u$ on zero and $v$ on one. On $(a,b,c,d,e,a')$ take
$ u=[d;e,not a'], quad v=[c;1,u], quad g=[a;[b;v,u],[b;e,v]]. $
#panel((1.7fr,1fr,1fr),
 [#key[Inputs]],[#key[Essential sites]],[#key[Optimum states]],
 [Independent $a$ and $a'$],[6],[9],
 [Identify $a'=a$],[5],[10])
These two optima come from a separate exhaustive search. It tries each essential splitting site and shares identical residual functions. Counting the first implementation one happens to find would give only an upper bound.

#sec[How the limiting example works]
Conditioning on the copied bits gives $F(g compose p)<=1+(F(g)-1)2^b$. In the reverse direction, one scan computes a key and two residues and can then look up just one copied data bit. A logical read-once diagram has to preserve many possible future answers while that choice is unresolved. Residual counting works across adaptive orders.

For each positive integer $s$ the construction gives a physical program of size $Q$ and a logical minimum at least $(1-1\/s) 2^b Q$. Since $F(g)<=Q$, the estimate applies to both optima. Approaching the limit can require very large address tables.
#proof[#decl("PrimeTableSupremum") · #topic("walks/minimum.py")[Six-bit search] · #topic("residuals/")[Residuals] · #topic("walks/")[Prior work]]

#go[Randomness on a restricted family]
Let $x$ mark vertices of a suitable fixed bipartite graph of degree at most 100. A witness $y$ is either blank or a subset of $x$ containing an edge. Call $x$ allowed when it contains at most $3v\/8$ edges. A distinguished column contains the blank and every forbidden mask. It succeeds exactly on allowed inputs. Give every edge a singleton column for its endpoint pair. Complete the list to cover the full formula language with additional filters that exclude the blank.

#sec[Same family and list, different access]
Sample 150 directed arcs with replacement. Read at most 300 distinct endpoint bits nonadaptively. Report the first hit or use the distinguished index on a miss. A hit always succeeds. On a forbidden input at least $3\/400$ of the arcs are hits.
#panel((1.5fr,2.4fr),
 [#key[Selector]],[#key[Probes on the constructed family]],
 [Randomized],[At most 300 with pointwise error at most $(397\/400)^150<1\/3$.],
 [Deterministic, exact],[At least $393v\/800$ distinct physical positions on the blank input, even with unlimited local computation.])
#caution[The randomized selector has this guarantee only on the restricted family. Its seeds may each fail somewhere. Page 4 requires every eligible halting computation to be correct.]

#sec[How many answers can share the blank input?]
In a second model, each witness is available on a possibly empty input subcube, the dummy is always available and unique at zero, and successful filters containing it certify the edge bound. Take graphs of degree at most 100 with at least $99v$ directed arcs. Allow expected cost $t>=1$ at zero and error at most $1\/3$ everywhere.

For fixed $t$, a polynomial-size witness universe requires $Omega_t(v\/log v)$ successful answers at zero. A construction attains that order with constant probe cost. The universe size $M$ itself must satisfy
$ liminf_(v -> infinity) (log M)/(log v) >= 2 + (log(3\/2))/(log(32t)). $
#proof[#topic("sampling/")[Sampling proof] · #topic("banks/")[Model and bounds] · #decl("SelectiveBankWitnessCount")]

#go[What shared computation can bypass]
Across a cut, combine the left part of one positive input with the right part of another. A message for a witness test must let the combined input reproduce the second test result whenever both inputs carry the same message. The combined input can lie outside the set used to produce the messages.

#sec[Pay for a shared message once]
Suppose a common message has $a$ bits and each test has $w$ more. On a positive input one may choose a sufficient set of tests $F_j$. Agreement on their results must force the positive answer. Record $j$, the common message, and the extra messages on those tests. The number of records is at most
$ 2^a sum_j 2^(w abs(F_j)). $
If the graph contains an induced matching of $t$ edges crossing the cut, mark one endpoint of each edge and no other vertices. These $2^t$ independent sets need different records. For any two different choices one of the two ways of combining them puts both endpoints of an edge together.

#aside[A single determining set of $r$ tests therefore requires $a+w r>=t$. The common information may depend on the whole input. It enters the inequality just once.]
#sec[The limits are visible on the same example]
A matching admits a large cut when its partners are separated. A decomposition keeping partners together has only one crossing edge at its finest splits. The lower bound needs a costly cut *within the implementation’s permitted family*. On our locally sparse graphs, every recursive cover by two smaller sets has such a cut. Unrestricted gates need not expose the corresponding messages.

There is also a limit on adaptation. If the meaning of an index can depend arbitrarily and for free on the entire input, one index suffices. Interpret it as the singleton containing the first satisfying word. This assigns all search to the interpretation. Page 4 instead permits free affine observations and arbitrary output tables fixed in advance.
#caution[Checking each edge once with shared vertex wires decides independence in linear circuit size. An exponential state bound under limited access gives no circuit lower bound for this graph function.]
#proof[#topic("shared/")[Shared tests] · #decl("WitnessCutMatching") · #topic("hybrids/")[Approximate exchange] · #topic("advice/")[Information cost]]

#go[A sharp bound with shared bottom gates]
One lower bound on randomized selection goes through promise majority. A circuit on $n$ bits must reject every word with at most $x n$ ones and accept every word with at least $y n$ ones. For fixed $0<x<y<1$, consider an AND of $K$ disjunctions of signed conjunctions. The middle gates can reuse any of $M$ bottom conjunctions. Minimize $S=1+K+M$.

#aside[Whether signs are arbitrary or all literals are positive, the minimum satisfies
$ lim_(n -> infinity) (ln S)/(ln n) = 2 + (ln(1\/y))/(ln(y\/x)). $
For OR on top replace $(x,y)$ by $(1-y,1-x)$. For $(1\/3,2\/3)$ either polarity gives $log_2 6$, about 2.585.]
#sec[Why the cost of a shared term survives]
Pin some inputs to zero and one and price each surviving term by its remaining positive width and total free length. Choose a restriction with a bounded bill. In a DNF, test a term true when the remaining free inputs are all one. Its negative literals are already pinned. The first new zero kills this term. Repeating gives a failure bound even when terms overlap.

Among nearby restrictions minimize a weighted sum of the log number of still falsifiable middle gates and the number of extra pins. Forcing a shared term removes all its incident falsifiable gates. Comparing with the minimum bounds that incidence by the cost of forcing the term. The final count charges every bottom gate once. A random table of positive terms gives the matching upper exponent.

#sec[When the gap also shrinks]
Take $x=1\/2-Delta$, $y=1\/2+Delta$. For $Delta -> 0$ with $ln(1\/Delta)=o(ln n)$ the simultaneous limit is
$ (Delta ln S)/(ln n) -> (ln 2)/4. $
The factor $ln n$ matters. This concerns correctness on every promised word. It leaves faster shrinking gaps and distributional error criteria separate. The fixed symmetric result matches the upper exponent attributed to Ajtai by Cook.
#proof[#decl("PromiseDepthSharp") · #decl("PromiseDepthShrinking") · #topic("majority/")[Details] · #cite("https://drops.dagstuhl.de/storage/00lipics/lipics-vol182-fsttcs2020/LIPIcs.FSTTCS.2020.19/LIPIcs.FSTTCS.2020.19.pdf#page=2")[Cook]]

#go[Which prices can be forgotten?]
At a center $x$ a filter should isolate $x$ against all feasible alternatives $y$ with price no greater than the price of $x$. Two centers can share one filter exactly when neither threatens the other. The minimum number of filters is the chromatic number of the resulting conflict graph. Allowing overlapping filters does not improve the minimum. Assign each center any one filter that serves it.

#sec[An exact transition from polynomial to exponential]
Use a reflexive directed relation on an alphabet of size $N$. Costs $c(i,j)$ are real and vanish on the diagonal. For words of length $n$, require feasibility in every coordinate and add the costs. Write $P_n$ for the least filter count and $A_n$ for the maximum number of centers one filter can serve.
#panel((1.68fr,2.1fr),
 [#key[Nontrivial directed cycles]],[#key[Consequence]],
 [All have strictly positive total cost],[$P_n <= (n+1)^N$. Report each letter count. A change preserving those counts splits into cycles.],
 [Some cycle of length $ell$ has cost at most zero],[$P_n >= (ell\/(ell-1))^n$ and $A_n <= (N-1)^n$ at every length. Equality of prices already matters.])
The nonpositive case keeps only loops and the forward cycle edges. Identity minus the cycle edges has a null vector. Tensor powers bound a compatible class within each type. Repeating the class absorbs the polynomial count of types.

#sec[Signs alone lose the exchange rate]
A balanced move preserves all letter counts. Every nonpositive balanced move for price $c$ is also nonpositive for price $p$ on the same relation exactly when there are a multiplier $t>=0$ and a potential $f$ with
$ p(i,j)<=t c(i,j)+f(j)-f(i) $
on each edge. Equivalently test nonnegative integer combinations of at most two simple cycles. A negative cycle can offset a positive cycle. Keeping only the sign of each cycle misses what happens when two are combined.
#proof[#topic("anchors/")[Coloring] · #topic("orders/")[Cycle criterion] · #topic("duality/")[Two cycles] · #topic("pairing/")[Separations]]

#go[Deleting terms and rewriting formulas]
A monotone DNF is a disjunction of terms requiring certain bits to be one. A term with support $A$ succeeds on a zero set $B$ exactly when $A inter B=emptyset$. Thus a negative answer means that $B$ meets every term. Such a set is a transversal.

#sec[The price of keeping original terms]
With term width at most $a$, inputs having at most $b$ zeros and any fixed linear order of term prices, a family of at most
$ N=binom(a+b,b) $
original terms preserves every budget threshold. This is sharp. Sort a minimal representative by price. Each term $A_i$ has a private zero set $B_i$ meeting every earlier term. This is exactly the skew set-pair hypothesis.

Assign distinct nonzero real labels to the sites. For $B$ take the coefficients of the polynomial with those roots, padded to degree $b$. Evaluate it at the labels of $A$ and multiply. Pad to homogeneous degree $a$ in the coefficients with powers of the nonzero constant coefficient. The evaluation matrix has a nonzero diagonal and zeros above it. The polynomial space has dimension $N$.

#aside[All $a$-subsets of an $(a+b)$-set attain the bound. Each complement forces one particular term. Yet the unpriced formula is always true on the promise. With arbitrary rewriting one empty term suffices for this example.]

#sec[How much does new syntax buy in the worst case?]
Let $R(a,b,c)$ be the least universal number of new terms of width at most $a+c$ preserving unpriced answers on the same promise. For fixed $b>=2$ and $a$ growing, uniformly in $c>=0$,
$ (N-R(a,b,c))/N = Theta_b (min(1,(c+1)\/a)). $
Sublinear extra width guarantees only a vanishing fraction saved. For two zeros with unrestricted new width the exact worst case is $floor((a+2)^2\/4)$. The complete family above is a poor test of the worst case for rewriting.
#proof[#topic("families/")[Two families, transversals and DNF] · #decl("Priced") · #cite("https://people.cs.uchicago.edu/~laci/babai-frankl-book2024.pdf#page=119")[Babai and Frankl]]

#go[How many small tests suffice?]
Take $n$ objects. A test is a row of zeros and ones with at most $u$ ones. Every pair of columns must exhibit all four patterns across the rows. Write $M(n,u)$ for the minimum number of rows. This is a covering array of strength two with a row weight cap.

#sec[An exact translation]
Give each object one core bit and $c+2$ private padding bits. A row requires the core for every zero and all pads for every one. A zero input at a core forces a one in the row. A zero at a pad forces a zero. For row support $S$ the conjunction has width $n+(c+1) abs(S)$.

A negative input with a zero core and one zero at its own pad forces each replacement term to require either that core or every one of its pads. Delete redundant pad requirements for objects whose core is required. Any newly accepted input with at most two zeros is a consistent specification and hence was already positive. So the minimum number of replacement terms at width $n+(c+1)u+c$ is exactly $M(n,u)$.

#sec[One asymptotic formula across the regimes]
For $u>=2$, put $q=n\/u$, $z=u\/(u-1)$ and $A=(ln n)\/(q ln q)$. As $q$ grows, uniformly in the cap,
#aside[$ M(n,u) = (1+o(1)) q^2 (z+sqrt(z^2+4A^2))/2. $]
#panel((1fr,2.4fr),
 [#key[Regime]],[#key[Cost]],
 [$A -> 0$],[Pair coverage dominates. At $u=2$ every pair itself must be tested.],
 [$A -> 1$],[$M\/q^2$ tends to the golden ratio.],
 [$A -> infinity$],[Identifying the columns dominates. The leading cost is $q ln n \/ ln q$.])
The middle construction schedules some groups to cover pairs and others to distinguish columns on the same rows. Accounting separately for both tasks would miss the constant.
#proof[#decl("ArrayScaleThreshold") · #topic("scale/")[Three regimes] · #topic("design/")[Schedule] · #topic("spread/")[Lower bound]]

#go[A complete pair table can lose every bit]
For an object $i$, how many rows containing it stay private when up to $t$ other objects try to mask them? A rival masks every row in which it occurs. Let $L_i(t)$ be the smallest number of unmasked rows. Knowing all pair counts gives the answer for one rival. With two, the overlap between their masks matters.

#sec[A switch on 71 objects]
Use the following grid modulo 71. Each grid row and each grid column becomes a four-element test by adjoining one center.
#align(center)[#grid(columns:(137pt,218pt),column-gutter:20pt,align:horizon,
 table(columns:3,align:center,inset:(x:11pt,y:7pt),stroke:0.6pt+rule,
 fill:(x,y)=>if y==0 {wash} else {pale},
 [70],[1],[60],[7],[16],[65],[51],[54],[26]),
 [#key[Bit zero] \
 Add 0 to rows and 30 to columns. \
 #v(5pt)#key[Bit one] \
 Add 30 to rows and 0 to columns.])]
Both centers meet all nine grid entries once. Grid pairs do not change. The 36 unsigned cyclic distances are 1 twice and each of 2 through 35 once. Translate this construction by every $i$ and use a freely chosen bit $a_i$ there. The result always has 426 rows. Each object needs at least 24 rows to meet 70 others, so this is optimal.

#panel((1.08fr,1.8fr,1fr),
 [#key[Choice at $i$]],[#key[Rows lost to the two neighbors]],[#key[Private rows]],
 [Zero],[3, sharing a row through $i-1,i,i+1$],[21],
 [One],[4, all distinct],[20])
Each neighboring pair occurs twice. Every other pair occurs once. The two neighbors attain the worst loss in either case. The three-site check makes the result independent of the choices at the neighbors themselves.

#aside[One labelled pair table therefore realizes all $2^71$ possible answer patterns. Four independent copies and a strength-two orthogonal array for pairs between copies extend this to $n=71 dot 4^r$.]
#proof[#decl("ArrayCoalitionGrid") · #decl("ArrayCoalitionCube") · #topic("coalitions/switches.py")[Switch checks] · #topic("coalitions/")[Construction]]

#go[How many extra bits restore the answer?]
Fix $n=71 dot 4^r$, $d=(n+1)\/3$ and allow *any* minimum pair cover of cap four. Every object must occur at least $d$ times. Page 18 attains $n d\/4$ rows, so equality forces all weights to be $d$ and every row has four objects.

At $i$ there are $3d=n+1$ contacts with $n-1$ other objects. Two extra contacts are available. Either one rival appears three times, or two rivals appear twice each. In the latter case the two double contacts can overlap. Taking the best repeated contacts first and covering one further row per additional rival gives
$ L_i(t)=max(0,d-1-a_i-t) quad (t>=2), quad a_i in {0,1}. $
So one bit per object suffices to report the whole curve for $t>=2$. Even if the pair table is free, that many bits are necessary for *one* fixed $t$ between 2 and $d-2$. Every binary pattern occurs with the same table and different patterns demand different answers.

#sec[Exact success under errors]
Give the decoder the table, $m>=1$ possible messages and a freely chosen finite shared seed independent of the cover. Allow at most $h$ wrong entries. Optimize worst-case success over all minimum covers at fixed $t$ to obtain
#aside[$ 2^(-n) max_(D subset.eq {0,1}^n, abs(D)<=m) abs(union_(z in D) B_h(z)). $]
Here $B_h$ is a Hamming ball. For a fixed seed, restrict to the common table. At most $m$ output vectors are possible. Even arbitrary numeric guesses cannot cover more binary targets than $m$ balls. Average over all targets and then seeds. Conversely translate a best code by a uniform shared binary word. Every target then sees the average coverage.

#caution[For exact recovery the answer is $min(1,m\/2^n)$. With one bit missing, success is at most one half. For general $h$ the maximum union is itself a finite optimization. Three radius-one balls in dimension four cover at most 13 words, even though their volumes sum to 15.]
*Choosing questions.* Let the pair table choose $k$ distinct objects and a budget in this interval per object. Replace $n$ by $k$ in the coding formula. At the common table, every answer pattern on those sites still extends to a full word.
#proof[#decl("ArrayCoalitionRequests") · #decl("ArrayCoalitionVectors") · #topic("coalitions/public.py")[Small code search]]
#go[Every sufficiently large physical length]
Given $B$ bits of storage, we can specify one set of ordinary formula dimensions before seeing the programs, their wiring or their terminal labels. There are absolute positive integers $D,r$. Put
$ a=floor(B / (D(ceil(log_2 B)+2))). $
Use $N=100v r$ assignment bits, where $v$ is chosen below. At most $B^2$ fixed affine filters suffice for existence of answers.

#aside[*Single selector.* A deterministic program must have more than $2^a$ states if it selects correctly on all well-formed satisfiable inputs, retesting at most $a$ distinct physical positions on each. Each of the $B$ positions holds a fixed constant or one logical input bit with optional negation. At most $a$ logical positions may have multiple copies. Neither multiplicity nor the number of probes at a retested position has a separate cap.]

#sec[Multiple views with no charge for routing]
Allow up to $2^a$ programs with separate layouts, answer lists and eligibility tests of $a$ affine parity equations each. These data are fixed with the same copy allowance per layout. The successful program can vary with the input.

+ *Coverage.* On each promised formula some eligible program must halt within the retest allowance.
+ *Soundness.* Every eligible halt must isolate one assignment of the original formula, even when over budget. Other branches may loop.

Some program still needs more than $2^a$ states. This takes no position on whether a faulty record necessarily admits any solution. If a branch sees identical records on two formulas, an eligible halt must solve both.

#sec[Why the length and copy costs fit]
Choose even $v$ so that the binary prefix length obeys $L(v)<=B<L(v+2)$. The upper endpoint is at most $800r(v+2)(ceil(log_2 B)+2)$. For the earlier exponent $floor(v\/C)$, take $D=1600r max(ceil(C\/2),95)$. Evenness gives $a<=floor(v\/C)$ and $2a<=floor(v\/95)$. A retested source needs either two copies or a retested physical address. Charge the union once. A fixed-query cycle becomes an infinite loop on one logical bit, preserving partiality. Signed substitutions pull eligibility back to parity equations.
#proof[#decl("TriggerEnvelope") · #decl("TriggerLayouts") · #decl("ProbeDivergence") · #topic("triggers/records.py")[Tests]]
#go[Which arguments actually depend on which?]
These routes follow references in the compiled theorem statements and proofs. An arrow runs from an ingredient on the left to a result on the right, possibly through several intervening lemmas.

#sec[The affine construction on page 5]
#align(center)[#slot(119pt)[SkipHosts.all_large]#arrow#slot(161pt,[PrefixFormula.all_large],bg:wash)]
#align(center)[#slot(119pt)[Joint counting]#arrow#slot(161pt,[PrefixFormula.all_large],bg:wash)]
It uses the original graph theorem and #raw("LabelCover.affine_complete"). The earlier graph result suffices here. A fixed filter index decodes the graph answer.

#sec[Arbitrary output subsets at every large length]
#align(center)[#slot(111pt)[Rich graph inputs]#arrow#slot(125pt)[Corner counting]#arrow#slot(147pt,[FiberCorner.all_large],bg:wash)]
#align(center)[#slot(111pt)[Local certificates]#arrow#slot(125pt)[Trigger.all_large]#arrow#slot(147pt,[Trigger.unrestricted],bg:wash)]
#align(center)[#slot(111pt)[Fixed-query cycles]#arrow#slot(125pt)[Signed layouts]#arrow#slot(147pt,[Trigger.every_length],bg:wash)]
The first line supplies the graph estimate for the second. The last line adds coverage, soundness and the length calculation to the second. This route reaches the counting lemma behind the graph result without invoking the earlier #raw("SkipHosts.all_large") theorem.

#sec[Two separate uses of distinctions]
#panel((1.22fr,2.4fr),
 [#key[Result]],[#key[Proof ingredients]],
 [Deleting terms],[Private continuations in the priced theory give the representative bound used in the set-pair argument.],
 [Public questions],[The cyclic trade supplies the full binary cube at a fixed public table. A section and a symmetry argument reduce recovery to covering by balls.])
#caution[The priced theory motivated the selector question. Its private-continuation theorem occurs in the deletion proof. It is not a premise of the arbitrary-output selector bound.]
#proof[#decl("PrefixSelection") · #decl("FiberCornerCount") · #decl("TriggerEnvelope") · #decl("ArrayCoalitionRequests")]

#go[How to check and use these results]
The proofs are in Lean at revision #cite(repo+"commit/"+commit)[#raw(commit.slice(0,12))]. The links on each page point to that revision. Each source directory explains the problem, assumptions, related work and finite controls. For a minimal replay of the main selector result, run from the Lean project with the pinned dependencies available.
#block(width:100%,fill:pale,inset:10pt)[
#raw("lake build Mettapedia.Combinatorics.WitnessRigidity.TriggerEnvelope\nlake env python3 -B ../../tools/witness-rigidity/replay.py TriggerEnvelopeAudit\npython3 -B ../../tools/witness-rigidity/compatible/priced/isolation/triggers/records.py",block:true)]
#sec[What was checked]
#panel((1.12fr,2.6fr),
 [#key[Scope]],[#key[Evidence]],
 [Selection series],[226 proof milestones, 1,661 new Lean modules, 6,401 named checks and 226 finite control scripts.],
 [Combined declarations],[16,732 distinct checks across 510 imports including the earlier theory.],
 [Kernel replay],[5,843 isolated Lean sources including audit drivers. The axiom scan covers all 74,646 constant entries in 5,263 imported project modules.])
The combined replay passed with only #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). Independent finite checks supplement the proofs. A replay checks a formal statement. Its interpretation still depends on the stated input, cost and success conventions.

#sec[Where to use the theory]
The most direct design test is to specify who may inspect which bits, when the answer becomes fixed, and how many histories can share a state. Then look for two inputs a proposed representation merges even though their future acceptable answers differ. Pages 10, 11 and 18 give explicit cases.

#aside[The unrestricted complexity question remains open. Any further transfer must justify the cost of information reused at shared gates, including the cost of changing the observation order. On the graph predicate the unrestricted answer is already cheap.]
#proof[#topic("audit.py")[Combined audit] · #cite(price.replace("/tree/","/blob/")+"guide/recheck.py")[Full replay] · #topic("")[Proof map] · #topic("percent/")[OpenGoat graph application]]
