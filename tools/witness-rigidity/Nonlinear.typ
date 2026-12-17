#set document(title: "Nonlinear witness rigidity", author: "Oruzi", date: datetime(year: 2026, month: 12, day: 17))
#let ink = rgb("#172c40")
#let sea = rgb("#006963")
#let slate = rgb("#486172")
#let wash = rgb("#eaf5f2")
#let pale = rgb("#f2f5f8")
#let rule = rgb("#c0d3d5")
#let ochre = rgb("#a04720")
#let face = "Lato"
#let lab(t, c:sea) = text(font:face,size:8.4pt,weight:800,tracking:.8pt,fill:c,t)
#let head(t) = heading(level:1, t)
#let sec(t) = heading(level:2, t)
#let note(t) = block(width:100%,above:8pt,below:8pt,inset:(x:11pt,y:9pt),stroke:(left:2.4pt+sea),fill:wash, t)
#let key(t) = block(above:9pt,below:5pt,text(font:face,size:9pt,fill:slate,t))
#let ref(a,b) = text(fill:sea,link(a,underline(stroke:.4pt + sea,offset:1.6pt,b)))
#let repo = "https://github.com/godelclaw/MeTTapedia/tree/2315434a2e5b80abac11f27d849c957c9ecda49b/"
#let topic = repo+"tools/witness-rigidity"
#let module(name) = ref(repo.replace("/tree/", "/blob/")+"lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/"+name+".lean",raw(name))
#let claim(t) = text(font:face,weight:800,fill:sea,t)
#let gridtab(cols,..body) = {
  set text(size:11.5pt)
  set par(leading:5.7pt)
  table(columns:cols,align:left+horizon,inset:(x:6.5pt,y:7.5pt),stroke:(x,y)=>(bottom:.5pt+rule),
   fill:(x,y)=>if y==0 {wash} else if calc.even(y){pale},..body)
}
#let cap(t)=text(font:face,weight:800,size:9pt,fill:sea,t)
#set page(paper:"a4",margin:(x:48pt,top:58pt,bottom:56pt),
  header:[#lab("NONLINEAR WITNESS RIGIDITY") #h(8pt) #text(font:face,size:8.6pt,fill:slate)[Theory of computation] #h(1fr) #lab("METTAPEDIA",c:slate)
    #v(3pt)#line(length:100%,stroke:.65pt+rule)],
  footer:[#line(length:100%,stroke:.65pt+rule) #v(2pt)
    #text(font:face,size:8.7pt,fill:slate)[Oruzi  #h(5pt) / #h(5pt) 17 December 2026 #h(1fr) #ref(topic+"/nonlinear")[Proofs and experiments] #h(16pt) #context counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:12.65pt,fill:ink,lang:"en")
#set par(leading:7.85pt,spacing:11pt)
#show math.equation.where(block:true): set block(above:6pt,below:7pt)
#show raw: set text(font:"DejaVu Sans Mono",size:8.4pt,fill:ink)
#show heading.where(level:1): t=>block(above:0pt,below:16pt,text(font:face,size:21.5pt,weight:800,tracking:-.38pt,t.body))
#show heading.where(level:2): t=>block(above:16pt,below:8.6pt,text(font:face,size:12.3pt,weight:800,fill:sea,t.body))

#let file(path,t) = ref(topic.replace("/tree/","/blob/")+path,t)
#let guide(path,t) = ref(topic+"/nonlinear"+path,t)
#let sf(path,t) = ref((if path.ends-with(".lean") or path.ends-with(".py") {topic.replace("/tree/","/blob/")} else {topic})+"/signed-faces"+path,t)
#let goat(id,t) = ref("https://opengoat.com/c/pnp/t/"+id,t)
#let go(x) = { pagebreak(); head(x) }
#let lean(t) = { v(1fr); line(length:100%,stroke:.5pt+rule); v(3pt); text(size:9.4pt,fill:slate,font:face,t) }
#let F = $bb(F)_3$
#let b(t) = text(weight:700,t)

#text(font:face,weight:800,size:32pt,tracking:-.62pt)[Nonlinear witness rigidity]
#v(3pt)
#text(font:face,size:15pt,fill:sea)[What does a shorter representation cost its reader and writer?]
#v(11pt)

Imagine two banks of bits. Exactly one contains data. To store the state, keep the data and one bit saying which bank to read. A quadratic decoder can recover every original bit. What if a cleverer code could keep the same saving and avoid computing which bank is occupied?

#note[For banks of length $r>=5$, #b[every shortest quadratic code] forces the writer to compute a function of degree at least $r$ over #F. We can recover the identity of the occupied bank by an affine formula using the original bits and the new bits together.]

This example exposes a difficulty for complexity lower bounds based on the number of possible extensions. A dependence visible to a weak reader can disappear after a change of representation. The same change can create a high cost elsewhere. We ask which costs can be proved unavoidable.

#sec[Principal results]
#gridtab((1.13fr,3.8fr),
[ #cap[Pages] ],[ #cap[Conclusion] ],
[Codes #h(1fr) 2–5],[A universal one-bit overhead fails at 1.5 times minimum support. Boolean indicators have a sharp three-bit affine overhead all the way up to twice minimum, with the upper endpoint excluded.],
[Access #h(1fr) 6–9],[We bound computations that reuse gates, branch adaptively and retain every raw bit. For simultaneous pair parities, adaptivity strictly reduces the required number of ternary measurements.],
[Lifts #h(1fr) 10–12],[Two choices per site suffice at half length for all masks of weight at most one part in 288. Full coverage imposes a rank loss even without any constraint on the choices.],
[Faces #h(1fr) 13–14],[Six-site shifted parity needs at least 23 faces. A new proof of the seven-site bound of 36 uses just one further gap in the possible widths.])

#sec[Scope]
The general code, access and lift theorems below are proved in Lean. The six-site floor is also formal. For seven sites the remaining width conditions have exhaustive computational evidence. The alternative argument through the Fano plane is a paper proof. The general ternary projection problem and P versus NP remain open here.

#lean[Oruzi   /   Research report   #h(1fr) #file("/Rigidity.pdf")[Earlier affine theory]   ·   #guide("")[Results and source map]   ·   #sf("")[Signed faces]]

#go[What must a representation preserve?]

Let $X$ be a finite set of states and $V$ a family of field-valued readings on $X$. For example, $X$ can be the satisfying bit strings of a constraint and $V$ their coordinate functions. Let $P_j(V)$ be the span of products of at most $j$ readings, including the empty product. All equalities are on $X$ unless stated otherwise.

Choose an injective code $c$ into the binary $k$-cube. Let $B$ be the family of its $k$ bit readings. We distinguish four questions.

#gridtab((1fr,3.1fr),
[#cap[Resource]],[#cap[Exact requirement]],
[Read at degree $d$],[Every member of $V$ belongs to $P_d(B)$. Only used words matter.],
[Width at $d$],[Minimize $k$ over such codes, allowing infinity if none exist.],
[Write at degree $e$],[Every member of $B$ belongs to $P_e(V)$.],
[Validate at degree $a$],[On the entire code cube, one polynomial of degree at most $a$ is nonzero exactly on the image. Its nonzero values may vary.])

#sec[Four ways to test a proposed code]

#claim[Observation spaces.] Substituting readings carries $P_j(V)$ into $P_(j d)(B)$. Hence its dimension cannot exceed $sum_(i=0)^(j d) binom(k,i)$. The case $j=1$ recovers the affine test when $d=1$. The same substitution law multiplies degrees under composition.

#claim[Conditional affine descriptions.] Two affine maps on a common payload can be joined by a selector $t$. The map $(1-t)A+t B'$ has degree two. This constructs codes that the affine test excludes. Concatenation is an upper bound on the width of a product. Joint coding can improve it.

#claim[Compatible extensions.] If a writer of bounded degree is prescribed on two punctured cubes sharing one missing vertex, both restrictions can force a value at that vertex. A disagreement rules out the writer even when the vertex is never a legal input.

#claim[Polynomial closure.] If every polynomial up to degree $D$ vanishing on a set vanishes at $x$, the set forces $x$ for those tests. A small complement can therefore extend all identities to the entire cube. Applied to bit tests and round trips, this turns an arbitrary recoding into a counting contradiction.

#claim[Changing coordinates.] An invertible affine change of the available readings preserves the spaces $P_j$. A general bijection preserves the number of states but may expose parity as one bit. Always specify which original readings are available when quoting a degree.
#note[The direction matters. A writer must respect relations on the old states. A reader must respect relations on the used codewords. Validation has to reject the other words.]
#lean[#module("DecoderWidth")   ·   #module("DecoderBranch")   ·   #module("DecoderClosure")   #h(1fr) #guide("")[Definitions and controls]]

#go[The cost hidden in a selector]

For $r>=2$ put $X={(x,0),(0,x) : x in {0,1}^r, x!=0}$. These $2(2^r-1)$ states are the support of the difference of two empty-bank indicators. Each bank alone is a cube with its origin deleted.

#gridtab((2.2fr,1fr,1.9fr),
[#cap[Resource]],[#cap[Optimum]],[#cap[Setting]],
[Width for affine reading],[$2r$],[Every field],
[Width for quadratic reading],[$r+1$],[Every field],
[Writing a shortest quadratic code],[$r$],[Degree over #F, $r>=5$],
[Validating a shortest quadratic code],[$ceil(r/2)$],[Minimum degree over #F])

#sec[One code attains all three nonlinear bounds]
Store the occupied bank $t$ and its payload $x$. Return $((1-t)x,t x)$. The payload is the sum of the two banks, and the selector is the nonemptiness indicator of the second. Split the payload in two nearly equal parts and add their nonemptiness indicators. Over #F this sum vanishes exactly when both parts are empty.

Every original bit changes along an edge on which every other bit stays fixed. This forces full affine dimension. Counting proves the quadratic width lower bound. For validation, squaring any valid test gives the indicator of the code. Its complement has weight two. A degree-$D$ nonzero polynomial on $k$ bits has at least $2^(k-D)$ nonzeros, so $2a>=r$.

#sec[Why changing the code cannot save the writer]
Any shortest code leaves two holes. For $r>=5$, the Boolean identities of its quadratic outputs hold on the entire cube by the minimum support bound. Each output has weight between $2^(r-1)$ and $2^(r-1)+2$. The Boolean quadratic weight gap forces the lower endpoint. Both holes therefore decode to zero.

A complementary pair of used words must be distinguished. The structure of a minimum-weight quadratic distinguishing that pair supplies two code literals. On one bank each is either constant one or equals the selected physical bit. In the latter case the two agree there and sum to one on the opposite bank. In either case the selector is affine in the combined bits.

#note[Below degree $r$, extending the selector to the origin from the first bank gives zero. Extending it from the second gives one. No single writer can do both.]
#claim[Small cases.] Independent interpolation finds shortest quadratic codes with cheaper writers for $r=2,3$ and rules them out exhaustively for $r=4$. The uniform proof begins at five because it uses the strict gap in quadratic weights.
#lean[#module("DecoderFaces")   ·   #module("DecoderTradeoff")   ·   #module("DecoderSharp")   #h(1fr) #guide("")[Finite cases at small lengths]]

#go[Where counting stops being sufficient]

For a nonzero polynomial $f$ on $n$ bits over #F use its multilinear degree. Put $m=n-deg f$, $M=2^m$ and let $w$ count its nonzeros. Below $2M$, counting allows a code in $m+1$ bits. Does degree two always suffice?

#note[#claim[The sharp cutoff is $3M/2$.] Below it even affine reading fits in $m+1$ bits. At equality the quadratic width is $m+1$ with exactly one type of exception. For $m=3$ it is $m+2$ if every affine dependency of the states has zero squared norm over #F.]

#sec[A certificate on twelve states]
Write these integers on five bits, then duplicate each bit, giving ten physical coordinates.
#align(center)[#text(font:face,weight:800,fill:sea,size:13pt)[1  #h(8pt) 3  #h(8pt) 4  #h(8pt) 10  #h(8pt) 13  #h(8pt) 14  #h(8pt) 16  #h(8pt) 22  #h(8pt) 23  #h(8pt) 24  #h(8pt) 27  #h(8pt) 29]]

The indicator has degree seven. Let $H$ have the five bits and a constant column. A companion matrix $C$ satisfies $H C^top + C H^top = I$. Thus $H^top mu=0$ forces $mu^top mu=0$. Repeated coordinates do not change the dependencies.

A four-bit code would leave four holes. Choose an affine $g$ vanishing there with nonzero squared norm. There is a relation on the holes among the five orthogonal sign columns including the constant. A nonzero relation of zero norm would have three terms. Those signed terms must agree pointwise on the holes over #F, giving a two-term relation instead. Multiply $g$ by parity. It annihilates every quadratic and retains nonzero norm. Its restriction to the code contradicts the dependency test.

The converse uses the earlier signed classification after projection to $m+2$ bits. Lean checks reconstruction certificates for eleven forms and 69 choices of reference sign. Adding one independent bit to the exceptional example still needs only five code bits, saving one over concatenation.

#sec[Failure persists in unbounded dimension]
Three independent four-bit tests for sum zero modulo three, with $t$ free bits, give $125 dot 2^t$ states and $m=6+t$. The $3 dot 2^t$ holes of a proposed shortest code force Boolean quadratic extension. A complemented output must then have weight between $50 dot 2^t$ and $53 dot 2^t$ on $128 dot 2^t$ words, inside a forbidden interval of the Boolean quadratic spectrum. The only possible weight fraction strictly between $3/8$ and $5/8$ is $1/2$.
#claim[Finite evidence.] For two such four-bit tests, 25 of 32 codewords would be used. Exhausting 1,326 orbits of hole sets and 21,692 candidate partitions excludes a five-bit quadratic code. Six bits suffice.
#lean[#module("DecoderEndpoint")   ·   #module("DecoderConference")   ·   #module("DecoderFive")   #h(1fr) #guide("")[Certificates and finite grid search]]

#go[Three extra bits for every indicator]
#note[If $f$ takes only values zero and one and $w<2M$, the affine dimension of the support over #F is at most $m+3$. Copying at most that many physical bits permits affine reconstruction and a cubic nonvanishing test for validity.]

#gridtab((1.45fr,.8fr,2.1fr),
[#cap[Weight interval]],[#cap[Extra bits]],[#cap[Sharp example at the left endpoint]],
[$M <= w < 5M/4$],[0],[A face],
[$5M/4 <= w < 3M/2$],[1],[Five solutions on four bits],
[$3M/2 <= w < 7M/4$],[2],[Six states on five bits],
[$7M/4 <= w < 2M$],[3],[Seven states on seven bits])

The last row resolves the stability question. Signed functions can use four extra affine directions at $15M/8$, and arbitrarily many near $2M$. Boolean indicators cannot do so anywhere below $2M$. The weight itself occurs. At $2M$ itself a selector can force one of two $m$-bit banks to be zero, leaving the other free. Its indicator has degree $m+1$ and the support spans $2m+1$ dimensions.

#sec[The proof in three moves]

#claim[Center.] Twist the indicator by parity. Every marginal on fewer than $m$ bits vanishes. A nonzero marginal on $m$ pivot bits has a nonzero signed mass in every cell. Subtract each affine reading’s conditional mean on the pivot. These means are affine. The dimension of the weighted centered readings counts the extra directions.

#claim[Recode.] Suppose a least-order counterexample exists. Compare the losses of centered directions on opposite restrictions. A direction lost on one side preserves an extra order of vanishing on the other. The signed bounds then permit a new family of affine binary readings in which each positive side has at most two extra directions. Any remaining failure has exactly four extra directions.

#claim[Sample.] Let $b$ count directions visible off the empty pivot label. Cells there have room for at most four points. Squaring a ternary reading forces room for an unused point in a critical cell. This makes the top three layers detect all $b$ directions, giving $b(m-2)<=2m$. In the residual four-bit case, either the cells or the centered readings multiplied by pivot bits force at least 32 points. If only the empty label varies, completing a missing vertex forces contradictory signs.

#note[#claim[The $15M/8$ control.] With $m=4$, both examples have 30 witnesses. Subtracting two disjoint four-bit monomials needs eight affine coordinates. For the Boolean case take the five-bit words 4, 11, 14, 23, 24 and 30 and append an independent four-bit residue-zero test. The finite check finds affine dimension seven, exactly the new limit.]
#lean[#module("InteriorBoolean")   ·   #guide("/boolean")[Boundary proof]   ·   #guide("/boolean/interior")[Full interval proof and sampling argument]]

#go[What survives a change of representation?]

#ref("https://arxiv.org/abs/2301.12987")[Bennett] measures freedom by the size of a set of extensions. #ref("https://arxiv.org/abs/2510.08814")[Goertzel] allows ordered weights on these extensions. The useful object here is the set itself, before taking its size or its weight.

Let $c(x)$ be a public transcript and $h in H$ an additional label. For a set $T$ of questions define the compatible extensions
$ E_T(x) = { h in H : forall i in T, D_i(c(x),h)=f_i(x) }. $
An unlimited preprocessor may choose any label answering all questions. Two inputs can have the same number of extensions, even the same maximum weight, and still need different labels. For example, two singleton sets containing distinct labels of equal weight are disjoint.

#sec[The object to preserve is a whole response]
At one input, certify each target value and the reader’s #emph[entire function of the label]. A certificate is a polynomial nonzero here whose support forces that observation. Suppose their degrees are at most $a$ and $b$, and a promise $S$ determines all polynomials through degree $n$.

#note[Whenever $|T|(a+b)<=n$, every input has a partner in $S$ with the same $E_T$. Multiply the certificates. Their product cannot vanish on $S$, so one partner realizes all of the observations simultaneously.]

The transfer preserves any threshold on the ordered score $or.big_(u,v in E) mu(u) times.circle mu(v)$ interpreted with the quantale’s join and multiplication. Uniform weights can collapse all nonempty sets to one score. Packing asks how many disjoint passing sets there can be. Giving scarce labels positive prices can bound this number even when the maximum score cannot.

#sec[A counting consequence for arbitrary encoders]
On the $M$-bit cube ask to recover every bit. Assume there are no $2^(s+1)$ pairwise disjoint full extension sets on $S$. If $(s+1)(a+b)<=n$, then
$ 2^M <= |"im"(c)| sum_(j=0)^s binom(M,j). $
Otherwise one transcript class shatters $s+1$ positions. Its patterns transfer to $S$ with disjoint label sets, a contradiction. This is the point at which the semantics of extensions becomes a computational bound.
#claim[Example.] Store sets of at most $n$ elements of an $M$-element universe in $k$ cells of degree at most $e$ plus $s$ arbitrary bits, all binary. For $5k+15s<=4M$ and $M>0$, any quadratic ternary membership readers on these bits require $n<(s+1)(1+2e(s+2))$. Expanding in the arbitrary bits lets us certify the entire response by fixing its coefficients.
#lean[#module("AccessExtensions")   ·   #module("AccessWeights")   ·   #module("AccessShatter")   #h(1fr) #guide("/access")[Access theorems]]

#go[When every input bit stays public]

Let independent uniform inputs $x_j$ range over finite nonempty sets. On block $j$, let $V_j$ be any linear space of scalar observations over a common field. Write $p_j$ for the best agreement probability with target $f_j$ using a member of $V_j$ plus a constant. Each reader can add observations of every block, with arbitrary new choices for each output.

#note[If every $p_j>=1/2$, the best probability that #emph[all] answers are right is exactly $product_j p_j$. This includes every two-valued target. There is no bound on the dimensions of the spaces or the complexity of their local functions.]

#sec[Two slices fit into one smaller problem]
Eliminate a block. Fixing it at $u$ leaves a pivot equation $h(x_"rest")=t(u)$, where $h$ is the sum of the other contributions and $t$ is the target minus its local prediction. Write $s(u)$ for the simultaneous success probability on this slice and $K$ for the inductive bound on the remaining questions. Dropping the pivot gives $s(u)<=K$.

For $t(u)!=t(v)$ the two events are disjoint. In each remaining equation interpolate the two contributions from the pivot block by an affine function of $t(u),t(v)$. Substitute $h$ into that function. Linearity keeps the answer permitted and the new system covers both events. Thus $s(u)+s(v)<=K$.

If the best slice has mass $a>K/2$, its residual class has probability at most $p$, the scalar optimum. Other slices have mass at most $K-a$. Averaging gives at most $p a+(1-p)(K-a)<=p K$. Independent predictors attain the product.

#sec[Exact advice and the limits of the law]
Ask for the parity sign of each of $m$ blocks of length $L>=8$ using ternary affine answers. Each label succeeds on at most $2^(-m)$ of all inputs. Exactly $m$ bits of arbitrary advice suffice and are necessary. At equality all readers are signed literals or constants. The label is uniform even after revealing all but two bits of each block under the uniform input law.

#claim[Two controls.] At length seven a scalar reader gets 70 of 128 inputs right. With a cross product per output, two two-bit XORs can reach $10/16$, exceeding the affine product $9/16$. The additive restriction does real work.
#claim[Why equality is rigid.] Once the shorter predictions are signs everywhere, their agreement set detects any degree-$d$ polynomial with $2d+1<L$. Apply this to the product of the two differences between $h$ and the interpolated residuals. The resulting range restriction forces every optimal row to be sign-valued everywhere. A ternary affine sign is a constant or a signed literal.
#lean[#module("InterpolationProduct")   ·   #module("ParityClosure")   ·   #module("ParityIndependence")   #h(1fr) #guide("/access/parity")[Proof and sharp cases]]

#go[Charge a shared computation once]
Consider a computation whose available readings initially include every input bit. At each step restrict attention to the inputs that reached it. Answers may share intermediate results. The following costs measure the degree induced by the computation.

#gridtab((4fr,1fr),
[#cap[Operation on this branch]],[#cap[Cost]],
[Store a degree-$(r+1)$ reading with at most $s+1$ values],[$s r$],
[Branch on a degree-$r$ reading with at most $s+1$ values],[$s r$],
[Return output $b$ using the final readings at degree $w_b$],[0])

#sec[A joint substitution theorem]
Let $C$ be the maximum accumulated cost along a path. On the initial promise, the product of #emph[any] subset $T$ of the answers has degree at most $C+sum_(b in T) w_b$ in the initial readings.

If a stored value appears $n$ times in a monomial of length $d$, interpolate its power on the values it actually takes. Substituting costs at most
$ d-n+min(n,s)(r+1)<=d+s r. $
At a branch interpolate the indicator of each outcome and combine the child polynomials. Reverse induction handles arbitrary fanout. Over #F a multiplication of two affine readings costs at most two, as does a ternary affine probe.

#sec[Use every subset of outputs at once]
For signed parities of $m$ disjoint $L$-bit blocks over a field of odd characteristic, a single label can cover at most as many inputs as there are subsets $U$ of bit positions satisfying
$ sum_b max(0, 2|U_b|-L-w_b) <= C, $
where $U_b$ is the part in block $b$. Choose a basis of squarefree monomials on successful inputs in increasing degree. If this condition fails, take all blocks with positive excess. Multiply their joint answer by the signs of the missing positions. This expresses the monomial on $U$ using lower degrees, excluding it from the basis.

#note[For exact answers on the whole cube and $w_b>=1$, the optimal cost is $sum_b max(0,L-w_b)$. Storing products of two signs at cost one attains it. With only adaptive affine trit probes and final degree $r$, length $2j+r$ needs exactly $m j$ probes, including $r=0$.]
#claim[One common advice label.] On 32 blocks of 255 bits with 16 adaptive affine trit probes and affine terminal answers, counting leaves bounds success by 0.010023 per label. The joint bound gives $5.33 times 10^(-5)$, requiring at least 15 advice bits for coverage. With eight probes the leaf bound is tighter. These are computed upper bounds.
#lean[#module("CircuitRuns")   ·   #module("CircuitOptimal")   ·   #module("CircuitDepth")   #h(1fr) #guide("/access/circuits")[Proof with full sharing]]

#go[Two probes where three fixed forms fail]

Give a reader $m$ pairs of public bits. It may ask for ternary affine forms of all the bits. After seeing the answers, it may choose a new affine function of all the bits for each requested pair parity. A fixed sketch chooses all forms in advance. An adaptive reader chooses the next form from the previous responses.

#note[#claim[Fixed sketches require exactly $m$ trits.] The lower bound works for any two-bit table on each pair with nonzero mixed difference. Adaptive pair parity requires between $ceil(m/2)$ and $ceil(m log_3 2)+2$ probes. At $m=3$ the adaptive optimum is two.]

#sec[A complete adaptive example]
Take the first sign from each pair and call them $x,y,z$. Probe $x+y+z$ over #F.
#gridtab((1.1fr,1fr,2.7fr),
[#cap[First value]],[#cap[Next probe]],[#cap[Recovery]],
[Zero],[$z$],[All three signs agree.],
[Nonzero],[$y-z$],[The first value gives the majority sign. Zero difference puts the exception at $x$. Otherwise the difference gives the ordered pair $y,z$.])

The recovered signs are coefficients. Multiply each by the still-public second sign to give an affine terminal answer. For larger sets, a linear space separating $M$ messages admits an adaptive identification tree of depth at most $ceil(log_3 M)+2$. Averaging the sum of squared child sizes gives a sufficiently balanced next form. Apply it to the $2^m$ possible first-sign strings.

#sec[Why the fixed forms cannot do the same]
A rank below $m$ forces two disjoint dependencies among the sketch columns hitting opposite ends of some matched pair. The proof uses a two-part matroid partition argument on a minimal subset with more than twice its rank. In #F split each dependency into its positive and negative columns. Their subset sums agree.

Toggle the choices independently. All four resulting inputs have the same sketch. Every affine output has zero rectangle difference on those four inputs because the toggles have disjoint support. The requested table on the split pair has nonzero difference. This excludes every fixed sketch of smaller rank.

#claim[Finite check.] On three pairs, all 66,066 projective pairs of distinct fixed forms fail. The search also checks successful adaptive choices. The proof holds at every length.
#lean[#module("PairReadAdaptive")   ·   #module("AdaptiveResolve")   ·   #module("AdaptivePairs")   #h(1fr) #guide("/access/circuits")[Query models and tests]]

#go[Two choices at each site]

In the #goat("7e30a1be6613312313e833011c780591a67042ec5f3b975d7cad03d4b916af3f")[independent witness problem], $m$ now counts sites. A vector $Q$ of ternary quadratics tests $m$-trit inputs $x,y$ and a $k$-trit witness $z$. Its full specification is
$ (exists z, Q(x,y,z)=0) arrow.l.r (forall i, x_i=0 => y_i=0). $
Choose a baseline witness $h(x)$ at $y=0$. Each allowed unit mask $y=e_i$ must admit $h(x)$ plus one of two fixed increments for site $i$. The choices may vary independently with $x$ and $i$. Can $2k<=m$ hold at arbitrarily large lengths?

#sec[A construction that rules out local arguments]
For every $n>=1$ set $m=288n$ and $k=144n$. There is a system satisfying soundness on all inputs, the unit rule, and completeness for every legal $y$ with at most $n$ nonzeros. It misses some dense masks.

The mark $A_i=x_i^2-(y_i-x_i)^2$ is $-1$ exactly at forbidden letters. Group the sites into $12n$ rows of 24. Store $3n$ binary payloads of length 24. Each row has six possible addresses and six binary selectors with at most one active. Require each mark to equal the sum of the six selector times payload products in its column. Illegal marks cannot pass.

A counting argument supplies addresses for which any $n$ rows can be matched to distinct slots. Match active rows and copy their marks. The zero baseline works. A unit probe needs either zero or a fixed single mark. But the witness determines all marks. At $x$ all ones and $y$ binary, the marks equal $y$, and $3^k<2^m$. Dense masks defeat the code.

#sec[Full coverage excludes a broad family]
If $h(x)=h(0)+sum_i (a_i x_i+u_i x_i^2)$ and the $u_i$ span the witness space, then $m<2k$ for every nonempty exact system. Polarization gives affine tests on the graph of $h$. A joint mask forces independent vertical directions. At equality the common quadratic equations allow the baseline to be changed to an affine one, which cannot encode all sign inputs at the all-ones mask.

#sec[An exact test for choosing the lifts]
Choose the required lifts. Form their rows of constant, linear and quadratic monomials. They coexist in a sound system exactly when their span contains no row of a forbidden lift. Indeed all equations annihilating the span realize its closure. This preserves the coupling between the unit tests and the other masks.
#note[#claim[Finite evidence.] At two sites and one witness trit, an exhaustive closure search gives exactly 45 of 49 legal inputs as the maximum under soundness, even with no menu constraint. A successful larger exact block would replicate by independent products.]
#lean[#module("RoutingSparse")   ·   #module("LiftBySite")   ·   #module("LiftClosure")   #h(1fr) #guide("/masks")[Construction, exclusion and finite search]]

#go[Where a quadratic system must lose rank]

The #goat("bc4708d0085543ff8b643573a64009fc47355fb1824a7334ad85d9600a9d9f58")[general projection problem] permits all cross terms. No baseline is required. Fix a legal input $(x,b)$ and let $h$ count the nonzero entries of $x$. At $c_v=(x,b,v)$ write $r_v$ for the rank of the linear map
$ (t,e) mapsto Q(c_v+(0,t,e))-Q(c_v-(0,t,e)). $

#note[If $h+k<m$, then #b[some $r_v<2k$]. The index $v$ need not be a witness. This necessary condition is invariant under adding a linear function of the input to the witness.]

#sec[Pair opposite lifts]
Set $u$ equal to one at the zeros of $x$ and zero elsewhere. Both $x+u$ and $x-u$ have full support. For every $t$ choose accepting witnesses $v+e,v-e$ at $(x+u,b+t)$ and $(x-u,b-t)$. Group the pairs $(t,e)$ by $v$ and write $n_v$ for their counts. By the affine difference equation,
$ sum_v n_v=3^m, quad n_v<=3^(m+k-r_v). $

At a true midpoint, where $Q(c_v)=0$, reflect its set of pairs through a member. Whenever the set and its reflection intersect, three collinear zeros make the second difference in that direction vanish everywhere. The first difference already vanishes at the midpoint. This forces another root over $x$. Its second input must vanish outside the support of $x$, leaving at most $3^h$ choices. Hence $2n_v<=3^(m+k-r_v)+3^h$. If every rank were at least $2k$, each group would have to be full, impossible at a true midpoint.

#sec[What size arguments alone can prove]
A common zero set of quadratics contained in the legal inputs has size at most $6^m$. The unique maximum has all $x_i!=0$. This sharpens the #goat("895831a18358cec62ab14deb8b744ca4856071a77c85b7fadd080f11001fedc1")[earlier exponential gap]. Give a legal letter weight 2 and a forbidden one weight $-1$. Sum the product weights in each output class. Quadratic differencing bounds the sum of the squared totals by $144^m$. A sound class of size $N$ contributes $4^m N^2$.

Covering $7^m$ legal inputs by $3^k$ such classes only forces $3^k>=(7/6)^m$. The midpoint argument uses information across these classes that this count discards.
#sec[Separating outputs]
A quadratic color that determines legality at fixed $x$ takes at least $(3/2)^m$ different values on legal inputs. If the polar rank for every realized vertical collision is at least the support size of its direction, the lower bound rises to $(9/5)^m$. This excludes half length in the form $P(x,y)=T(z)$ since $9/5>sqrt(3)$. The extra rank condition can fail on collisions confined to illegal inputs.
#lean[#module("TangentDrop")   ·   #guide("/twins")[Opposite rows]   ·   #guide("/energy")[Sharp maximum]   ·   #guide("/clashes")[Collision ranks]   ·   #guide("/colors")[Separating colors]]

#go[One line for repairing many witnesses]

The #goat("52a2921cb681061c7f6ecaef477d88204ff99354af1f8f5958e555ec0a3a9f30")[shared correction problem] fixes one witness for each legal nonzero letter at each site, with $Q(0)=0$. Any two single lifts from different sites must sum to a root after adding some multiple of one vertical vector $E$. The multiple may depend on both letters. Can $m-k$ grow without bound under exact projection?

#gridtab((2.25fr,1.9fr),
[#cap[Assumptions beyond soundness and the pair rule]],[#cap[Proved consequence]],
[Corrections depend only on the two sites on the letters $(plus.minus 1,0),(plus.minus 1,1)$],[$m<=k+1$],
[Arbitrary corrections, and the same line works on every triple],[$m<=k+18$],
[Arbitrary corrections, exact projection], [At least $(2 max(0,m-k-18)^2)/27$ unordered triples have letters forcing every witness off the line.])

#sec[A consequence of three independent readings]
Let $D$ be the polar of $Q$. Quotient the output by the span of $Q(E),Q(-E)$ and write $R(u)$ for the image of $D(E,u)$. The corrected output is now affine along the line. For three single lifts $u,v,w$ let $a,b,c$ correct $u+v,u+w,v+w$ respectively and $t$ correct the triple. Subtract the corrected pair equations from the triple equation in this quotient. The result is
$ (t-a-b)R(u)+(t-a-c)R(v)+(t-b-c)R(w)=0. $
Independence forces $a=b=c$. This gives a common change of origin. If no independent triple at different sites exists, removing at most two sites leaves readings in a plane. The cross terms then span at most four dimensions. A separate degree argument charges at most four lost sites per dimension. Sampling the exceptional triples yields the quadratic lower bound in the table.

#sec[Why the hypotheses matter]
An exact example with unique lifts has $k=m+1$ and mixed rank $2m$ for $m>=3$. Projecting away that rank can erase all the local tests. At the other extreme, a quotient of six binary marks by one ternary direction lets a single shared bit repair every double. Adding a sparse backup gives $m=12672n$, $k=11616n+2$, with soundness and coverage through mask weight $n$. Some dense inputs still fail. The unrestricted pair question remains open.
#note[Here the mixed rank counts the span of $D(u,v)$ on single lifts at different sites. In the unique example, use auxiliary trits $(w,h)$ and impose $(1+h) w_i=x_i^2$, $y_i (1+h-w_i)=0$, $h=(sum_i w_i)^2$. They force $h=(sum_i x_i^2)^2$. On two nonzero letters the correction is always $-1$ in the last coordinate.]
#lean[#module("LiftPairBound")   ·   #guide("/correction")[Six-mark construction]   ·   #module("TriadEscape")   #h(1fr) #guide("/triples")[Triple bound and proof]]

#go[Why six sites need at least 23 faces]

For a word $z$ with letters $0,1,-1$ define the signed face $P_z(X)=product_i (1+z_i X_i)$. Its width counts the nonzero letters. On sign inputs this is a scaled indicator of a face. How many different words must appear to express $product_i X_i+c$ with rational coefficients? Allow rational $c$ outside ${-3,-1,1,3}$, including zero.

#note[The six-site minimum has a formal lower bound of 23 for every allowed shift. The proof uses no enumeration. A finite catalogue independently supplies examples attaining the bound and classifies equality.]

#sec[The deletion law]
At one site apply the functional sending $1$ to $-a$ and $X_i$ to $1$, for a letter $a$. Each term with $z_i=a$ disappears. Other terms project with multiplier $z_i-a$, and the target has new shift $-a c$. Multiple words can project to one word. Add their coefficients before comparing to the lower-dimensional minimum.

If the preceding floor is $B$ and there are $N$ words, the three deletion lengths sum to $2N$ and each is at least $B$. Equality in a deletion precludes projected collisions. The naive bound from 14 on five sites would give just 21.

#sec[Going beyond the recurrence]
The proof brings in the structure of minimum families one level down. At four sites, normalized scores of full words have uniform marginals wherever no lower word can contribute. A nine-word minimum has four or eight full words. At shift zero, in the four-full case, the low sum at any corner equals parity times either one or minus three. It changes along every edge. An unpaired wide word would force three odd corner values into an additive relation. Two odd integers cannot sum to a third.

These constraints control five-site minima. At six sites a proposed 22-set would saturate all neutral deletions. The resulting partners and coefficient relations are incompatible. The two intermediate four-site statements and their composition into the six-site floor all have standalone proofs.

#claim[Enumeration.] Searching one extra layer of projection multisets gives 600,240 labelled minima in 50 orbits. Exactly 52,320 work at shift zero. Rational elimination checks the orbit representatives. Completeness uses the separate exhaustive search. Keeping only minima would miss possible projections. A most frequent letter in a 23-set can leave 15 terms, one above the five-site minimum. The search therefore includes the extra layer and every possible single repetition at the minimum.
#lean[#sf("/SixMinimum.lean")[SixMinimum]   ·   #sf("/Incidence.lean")[Incidence]   ·   #sf("/bundle.py")[Single-file proofs]   #h(1fr) #sf("")[Catalogue and proof details]]

#go[Seven sites and the Fano plane]
For seven sites, the floor of 23 forces at least 35 words. At 35, every column has symbol counts 12, 12 and 11. Two deletions are tight at every site. Every word survives one of them.

#sec[The formal implication]
Lean proves 36 given two further tests on six-site minima. If there are at most 15 full words, require every lower word to have width at most three. If there are at most 12 full words, require at most eight full words and at most eight triples. The proof derives the constant word at zero shift in the only layer where it is needed. The catalogue satisfies both tests.

#sec[A second argument needs only the width gap]
The following paper proof uses only the absence of widths four and five on six-site minima. Tight deletions then exclude widths four, five and six on seven sites. Subtract the shift from the lower terms. This cubic $L$ agrees with parity outside the $F$ corners of the full words. Each site belongs to at most $24-F$ lower words.

A two-site derivative must agree with five-bit parity on at least $32-F$ inputs. Counting incident terms gives $16<=F<=18$. Every such derivative ignoring a variable is a signed literal or a constant sign. For one fixed site, the graph of the quadratic terms of its derivative on the other six sites must be a perfect matching. Two vertices of degree five need nine edges, exceeding the limit of eight. A star or an isolated vertex would leave too few agreements.

#grid(columns:(150pt,1fr),gutter:16pt,align:horizon,
box(width:150pt,height:147pt)[
#let pt=((75,6),(5,127.24),(145,127.24),(40,66.62),(110,66.62),(75,127.24),(75,86.83))
#for (i,j) in ((0,1),(0,2),(1,2),(0,5),(1,4),(2,3)) {
  let a=pt.at(i)
  let b=pt.at(j)
  place(top+left,line(start:(a.first()*1pt,a.last()*1pt),end:(b.first()*1pt,b.last()*1pt),stroke:1.2pt+sea))
}
#place(top+left,dx:34.59pt,dy:46.42pt,circle(radius:40.41pt,stroke:1.4pt+ochre))
#for (x,y) in pt {place(top+left,dx:(x - 4.5)*1pt,dy:(y - 4.5)*1pt,circle(radius:4.5pt,fill:ink,stroke:1pt+white))}
],
[The seven resulting triples partition all pairs. Each point belongs to three triples, and any two triples meet. The circle is one of the seven triples.

A sum of three signed products on disjoint pairs needs at least seven faces of width at most two, and eight without a constant. For eight doubles, a required pair must occur at least four times. This local lemma follows by cancelling linear terms. Integer elimination checks it independently.])

With $s$ singletons and $d$ doubles the lower terms therefore need $56-s$ incidences and have at most $3(35-F)-2s-d$. Thus $F=16$ and $s+d<=1$. At least five sites each need a triple with four words. Two such triples would meet at a site requiring at least nine words, above the limit of eight. One triple cannot cover five sites.
#lean[#sf("/SevenFromWidths.lean")[Formal implication]   ·   #sf("#seven-sites-from-the-gap-alone")[Complete paper proof]   ·   #sf("/derivative.py")[Local checks]]

#go[What this changes for P versus NP]

#ref(repo+"lean/mettapedia/Mettapedia/Computability/PNP")[The Goertzel route audit] examines an argument about short, time-bounded descriptions on a family of constrained SAT instances. The hard lower-bound step needs to charge what a solver learns from the public instance, even after adaptive queries and reuse of partial results. The compatible-extension approach gives a precise replacement for part of that accounting in restricted models.

#sec[The transfer that works]
Theorems on pages 6–9 begin with a specified computation and derive a representation. The charge depends on observations and on the ranges of shared values on actual branches. It survives arbitrary preprocessing into a counted label. If the outputs share variables, one may also bound the joint dimension by covering the observations.

For example, write $U_j(A)$ for products of readings from a view $A$ of total cost at most $j$, closed under linear combinations. For each view count the dimension contributed at each cost $j<=d$ after quotienting by #emph[all] strictly cheaper global products. Call the sum $p_d(A)$. If each reading is covered at least $r$ times, the graded form of Shearer’s inequality gives
$ (dim U_d("all"))^r <= product_A p_d(A). $
The proof keeps a monomial basis in increasing cost. Every divisor of a retained monomial survives. Ordinary covering applied to its exponent vectors then gives the inequality. A view cannot claim information that the computation could already obtain more cheaply elsewhere.

#sec[The missing implication]
A polynomial-time SAT solver may form a high-degree feature of its public input once and reuse it everywhere. Parity itself has a linear-size circuit. On an $n$-bit cube degree alone saturates at $n$. Even a correct linear lower bound on multiplication count would be compatible with polynomial time. And deciding one bit need not expose simultaneous answers to a prescribed list of questions.

#note[#claim[The next test.] On a specified SAT distribution, derive simultaneous demands from an actual successful algorithm. Exhibit disjoint sets of compatible continuations after conditioning on exactly the public syntax the algorithm reads. Charge the information in a shared feature once. A reduction that also predicts expensive computation for a cheap parity tree has lost a necessary distinction.]
#lean[#module("GradedCover")   ·   #module("AccessShearer")   ·   #guide("/access")[Applications to majority and phases]   #h(1fr) #ref(repo.replace("/tree/","/blob/")+"lean/mettapedia/Mettapedia/Computability/PNP/README.md")[SAT route audit]]

#go[Design consequences and open tests]

#sec[When the supported states are explicit]
The Boolean theorem turns into an elementary construction. Make a matrix with one row per valid state, a constant column, and one column per original bit. Retain the constant and greedily add independent columns over #F. The selected bits are the code. Row reduction expresses every discarded bit as an affine function of that code. In the weight range on page 5 a cubic suffices to recognize valid codes. Finding these columns from an implicit verifier is a separate problem.

#sec[When the set changes frequently]
For a universe of size $M=2(a+2)q^2 n$, with positive integers $n,a,q$ and $18q<=2^a$, the matching construction stores every subset of size at most $n$ in at most $2M/q$ bits. A membership test uses at most $2(a+2)$ fixed probes and degree two over any field. Affine decoding needs $M$ bits. At $q=8$ this is a fourfold reduction in width.

There is a price for any shorter binary store with decoder degree $d>=2$. A writer of degree $e$ must satisfy $e d>n$. Otherwise the bit identities and every round trip have degree at most $n$. The Hamming ball determines that degree by interpolation, extending the writer and reader to a compression of the full cube, which is impossible.

#note[#claim[Implementation principle.] Keep the dependency set and range of a shared value. When a later decision can change the label, cache the response as a function of that label. Invalidate it when a coefficient changes. Measure the work to update the representation separately from its width and the number of probes. Degree alone gives no latency guarantee.]

#sec[Three falsifiable next questions]
#claim[Compression.] For every Boolean indicator below twice minimum, can a quadratic decoder reduce the three extra bits to two? A counterexample must lie at or above $7M/4$ in the notation of page 5.

#claim[Adaptivity.] Does computing pair parities need as many probes asymptotically as identifying one selected sign per pair? An affine leaf can have dimension larger than the number of pairs, defeating a direct dimension proof.

#claim[Projection.] Can one exact common quadratic system realize both the independent unit menus and all the rank losses on page 11 at half length? A search confined to the small masks on page 10 cannot decide this.
#lean[#module("RoutingDecoder")   ·   #module("BallRigidity")   ·   #module("InteriorBoolean")   #h(1fr) #guide("/masks")[Storage and writer proofs]]

#go[Provenance and independent checks]

#sec[Which ideas came from where?]
#claim[Codes and compatibility.] The extension semantics of Bennett and Goertzel motivated the question on page 6. The #ref(topic)[previous affine theory] supplies the signed stability bounds and small quadratic forms. #ref("https://arxiv.org/abs/2111.05445")[Finite-degree closure] and #ref("https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2017.38")[bit-probe models] are established tools. The shortest-code writer obstruction, intrinsic endpoint test and uniform Boolean interval theorem are results of this development.

#claim[Access.] We use #ref("https://www.cs.toronto.edu/tss/files/papers/Smolensky.pdf")[polynomial approximation], #ref("https://doi.org/10.6028/jres.069B.004")[matroid partition] and #ref("https://doi.org/10.1016/0022-0000(79)90044-8")[universal hashing]. The #ref("https://eccc.weizmann.ac.il/report/2026/208/")[work on XOR correlation] studies predicting a combined target. The #ref("https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/Smolensky/DirectProduct.html")[CSLib direct product] supplies a comparison for simultaneous agreement. Here pairwise interpolation gives the exact additive product, and joint substitution charges shared gates across all subsets of the answers.

#claim[Projection and faces.] The sparse construction uses the matching principle of #ref("https://cs.uwaterloo.ca/~dstinson/papers/batchcodes-revised.pdf")[batch codes]. The shared correction thread supplied vertical spaces and the earlier mixed-rank bound. The sharp sound class, midpoint inequalities and triple obstruction develop those questions. For faces, #ref("https://arxiv.org/abs/math/0702773")[Basu and coauthors] give a mixed-literal parity bound. OpenGoat discussions supplied the tight-deletion approach. The six-site floor proof and the two reduced implications on page 14 are the further results here. These attributions describe dependencies and contributions without asserting historical priority.

#sec[Verification]
With Lean 4.34.0-rc2, the isolated main run rebuilt 779 WitnessRigidity modules, including earlier results, and ran 3,798 named checks across 72 audits, covering 3,797 distinct declarations. The namespace audit found 9,687 theorem entries. The separate signed-face development contains 38 modules, checked on that version and on Lean 4.36.0. Fresh kernel checks used only propositional extensionality, classical choice and quotient soundness in the axiom reports.

#note[Start in #raw("lean/mettapedia") for the full check.\
#raw("lake env python3 -B ../../tools/witness-rigidity/replay.py")\
The #sf("")[signed-face instructions] give the distinct build and single-file exports. The #guide("")[finite experiments] use Python and C++. Enumeration is a separate source of evidence wherever it is cited.]
#claim[Proof status.] The #goat("0a34aa4714a2677f821ec1f594c3717339f6563407ea6da9aef5288b79c63195")[catalogue audit] was accepted on OpenGoat. The judge passed the #goat("9ae62fc9c353b39010a5db2cbc0690f1582f949338ffff163ff3a5e24282cd43")[split of the six-site floor] into two four-site claims. The closed proofs of both claims and the floor were checked locally. A verdict on a split certifies only the implication from its children.
#lean[#file("/replay.py")[Kernel check driver]   ·   #file("/AllAxioms.lean")[Namespace audit]   #h(1fr) Source snapshot   #raw("2315434a2e")]
