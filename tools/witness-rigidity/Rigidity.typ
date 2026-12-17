#set document(title: "How many bits describe a witness?", author: "Oruzi", date: datetime(year: 2026, month: 12, day: 17))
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
#let repo = "https://github.com/godelclaw/MeTTapedia/tree/7847cee74d625618e973a0b5d0271fba067cfef5/"
#let topic = repo+"tools/witness-rigidity"
#let module(name) = ref(repo.replace("/tree/", "/blob/")+"lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/"+name+".lean",raw(name))
#let claim(t) = text(font:face,weight:800,fill:sea,t)
#let gridtab(cols,..body) = {
  set text(size:11pt)
  set par(leading:3.1pt)
  table(columns:cols,align:left+horizon,inset:(x:6.5pt,y:7.5pt),stroke:(x,y)=>(bottom:.5pt+rule),
   fill:(x,y)=>if y==0 {wash} else if calc.even(y){pale},..body)
}
#let cap(t)=text(font:face,weight:800,size:9pt,fill:sea,t)
#set page(paper:"a4",margin:(x:48pt,top:58pt,bottom:56pt),
  header:[#lab("WITNESS RIGIDITY") #h(8pt) #text(font:face,size:8.6pt,fill:slate)[Combinatorics and theoretical computer science] #h(1fr) #lab("METTAPEDIA",c:slate)
    #v(3pt)#line(length:100%,stroke:.65pt+rule)],
  footer:[#line(length:100%,stroke:.65pt+rule) #v(2pt)
    #text(font:face,size:8.7pt,fill:slate)[Oruzi  #h(5pt) / #h(5pt) 17 December 2026 #h(1fr) #ref(topic)[Proofs and experiments] #h(16pt) #context counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:12.15pt,fill:ink,lang:"en")
#set par(leading:5.5pt,spacing:9.3pt)
#show math.equation.where(block:true): set block(above:6pt,below:7pt)
#show raw: set text(font:"DejaVu Sans Mono",size:8.4pt,fill:ink)
#show heading.where(level:1): t=>block(above:0pt,below:12pt,text(font:face,size:21.5pt,weight:800,tracking:-.38pt,t.body))
#show heading.where(level:2): t=>block(above:14pt,below:6.2pt,text(font:face,size:12.3pt,weight:800,fill:sea,t.body))

#text(font:face,weight:800,size:29pt,tracking:-.62pt)[How many bits describe a witness?]
#v(2pt)
#text(font:face,size:14.5pt,fill:sea)[Rigidity near minimum support on the Boolean cube]
#v(8pt)
Take five independent fair bits. Accept when the sum of the first four equals one modulo three. Now include the fifth bit in the check. Both rules accept ten strings. Would observing the fifth bit matter?

#gridtab((1.55fr,.72fr,1fr,1fr),
  cap[Rule],cap[Fair mass],cap[First, fifth 01],cap[First, fifth 11],
  [Check four bits],[$10/32$],[$3/8$],[$2/8$],
  [Check all five],[$10/32$],[$2/8$],[$3/8$])
The last two columns give conditional acceptance probabilities. Only the first rule lets us flip the fifth bit without ever changing the answer. This rules out describing every extremizer by one four-bit check. Both shapes are necessary. Under a degree bound, these two shapes turn out to be sufficient.

#sec[The extension question]
#ref("https://arxiv.org/pdf/2301.12987#page=4")[Michael Timothy Bennett] measures weakness by the size of an extension. #ref("https://arxiv.org/abs/2510.08814")[Ben Goertzel] asks how much information an observer can recover about witnesses in a proposed approach to P versus NP. Here the observation is a partial assignment. Its extension is the set of compatible witnesses. We retain the whole family of extensions. On page 9, this lets us detect when counting them changes a probability.

#note[
#claim[Main result.] Let a nonzero ternary multilinear polynomial of degree $d$ on $n$ Boolean inputs be nonzero on $w$ words. Put $m=n-d$ and $M=2^m$. If $w=(2-delta)M$ with $delta>0$, then every witness is recovered by affine formulas from at most
$ m + 1 + floor(log_2(1/delta)) $
of its physical bits. Signed examples attain every step from two extra bits onward. At $w=2M$ even a Boolean indicator can force every input bit to be retained.
]

For example, take $m=40$ and $w=(3 M) slash 2$. The ambient dimension can be arbitrarily large. A suitable choice of 42 bits suffices to reconstruct every accepted word, even if some of the unused input bits are essential to the definition of the predicate.

The proof turns local extension counts into global dimension bounds. A second result identifies exactly when a pattern of signed masses can come from an indicator after an affine change of coordinates. Both results give concrete tests for proposed representations.

#sec[How to read this report]
Pages 2–7 develop the proofs and separate signed from Boolean examples. Pages 8–11 cover inference and observation costs. Pages 12–15 give applications to constraints, polynomial closure and formulas. Pages 16–19 discuss lower bounds, a seven-site parity calculation for OpenGoat, and verification. The principal mathematical statements have Lean proofs. Circuit sizes are arithmetic cost analyses. Finite tests are identified separately.

#key[This work establishes structural and model-specific bounds. P versus NP remains outside the conclusions.]

#pagebreak()
#head[Two gaps from the extensions of one observation]
Let $f$ be a nonzero function on $n$ Boolean inputs with values in any field $K$. Write $d$ for its multilinear degree, $m=n-d$, $M=2^m$, and $w$ for the number of inputs with nonzero value. We call such an input a witness. The same inequalities hold with an upper bound on the degree, up to $n$.

#note[
#claim[Two sharp gaps.] The normalized weight $rho=w/M$ satisfies
$ rho in {1, 5/4} union [21/16, infinity). $
Even one affine equation modulo three attains each threshold with a Boolean indicator. Four bits summing to zero give five witnesses. Six bits summing to one give $6+15=21$. In both cases the indicator $1-L^2$ has degree two for the appropriate residual $L$.
]

#sec[A pivot that every witness set must cover]
Multiply the table by parity, writing $F(x)=(-1)^(|x|) f(x)$. Say that $F$ has order at least $m$ if every marginal on fewer than $m$ coordinates vanishes. Boolean inclusion and exclusion identifies this with the degree condition on $f$. It suffices to test the all-zero cells.

Choose a degree-$d$ monomial with nonzero coefficient. Observe its complementary $m$ coordinates $Y$. This is a #emph[pivot]. The mass of a cell $y$ on the pivot equals $c(-1)^(|y|)$ for a common nonzero $c$. Indeed the all-zero cell detects the chosen coefficient, and summing away one coordinate forces adjacent signs to alternate. So every cell has a witness, giving $w>=M$.

#sec[The cost of a failed prediction]
Normalize the signed first moment of any bit $x_i$ by the cell mass. Its prediction $g_i (y)$ is affine, since multiplication by one bit loses at most one order. These averages are field elements and can lie outside the Boolean alphabet. The residual $F(x)(x_i-g_i (y))$ has order at least $m-1$. It vanishes on singleton cells. A cell of size $k>=2$ can contribute at most $k<=2(k-1)$ hits. Thus each nonzero residual costs
$ M/2 <= "residual weight" <= 2(w-M). $
If all residuals vanish, every cell is a singleton. This proves the first gap.

#sec[Why the next gap is larger]
For $M<w<(21 M)/16$ the first gap forces every nonzero residual to have minimum weight $M/2$. It must meet a double, since larger cells contribute at most $3 (w-M) slash 2$. Pair the residual with its own bit and project. The resulting covariance is nonzero on that double. Order $m-2$ requires at least $M/4$ active cells, each using two hits. This exhausts the residual budget. On these cells the two hits exhaust the cell as well. Two active residuals must meet, and their mixed covariance synchronizes all their doubles. Every nonsingleton has a varying bit. Hence there are exactly $M/4$ doubles.

#sec[Where the argument comes from]
The ordinary minimum is a special case of a finite-grid nonvanishing bound. In the linked OpenGoat discussion, anItalianGeek treated the ternary gap and TheLarkInn used a first-moment residual over every field. The next step here is to reuse the first gap on the residual itself, then compare second moments across different readings. No division by two enters either gap.

#key[Lean  ·  #module("Spectrum")  /  #module("Stability")  ·  #ref("https://arxiv.org/abs/1508.06020")[Finite-grid minimum background]  ·  #ref("https://opengoat.com/c/pnp/t/9a5971858b47f4558769e230b393d9ccf8690e74ff6a7dbebad19242c20e3cc4")[First-gap discussion]]

#pagebreak()
#head[Exactly which indicators attain five quarters?]
Write $FF_3$ for the field of three elements. A copy block is a nonempty odd number of physical positions carrying one latent bit. Each copy can be independently complemented. Other positions are fixed to constants. Count every free coordinate in the weight.

#note[
#claim[Classification in both directions.] A ternary Boolean indicator of degree $d$ has $5M/4$ witnesses exactly when there are $m+2$ latent bits in copy blocks. After orienting the blocks, either four or five of the latent bits must sum to one modulo three. All others are free. The exact degree is
$ d = "number of pins" + sum_j ("size of block "j - 1) + 2. $
]

At the minimum there are $m$ independent blocks. Throughout $1<rho<3/2$, there are $m+2$ blocks with one sum check. For four checked labels, the target can be zero or one, equivalent by complementing all four. For five or more labels any target is allowed. The residue counts single out the two cases at five quarters.

#sec[Why a single relation emerges]
An affine reading $L$ is centered when $F L$ sums to zero over every pivot cell. For centered $L,H$, write $B(L,H)$ for the cell sums of $F L H$. If $L$ is nonzero somewhere on the support, then $B(L,L)$ is nonzero somewhere too. Otherwise every cell contains a zero of $L$, because a nonzero ternary square is one. That would leave fewer than $M/2$ hits for $F L$.

Two nonzero pairings must share a double. Each requires $M/4$ active cells, and without a shared double the two counts together would fit inside $w-M$. On a double the two masses are equal, and the two centered values are opposite. Hence $B(L,L)$ and $B(H,H)$ meeting on a double force $B(L,H)$ to be nonzero. If $L,H,L+H,L-H$ were all active, the pairings $B(L,H)$ and $B(L+H,L-H)$ would share a double. This is impossible over $FF_3$. Thus the centered readings span at most one dimension.

Applying this argument to prediction errors aligns all ambiguous bits up to complementation. Two auxiliary bits suffice to complete one affine sum. Comparing parity signs on the singles and doubles forces odd multiplicities. Conversely odd multiplicities preserve parity up to a global sign, so copying and pinning preserve the required moments.

#sec[What this gives for rank-$r$ systems]
For $1<=r<=n$ put $M_r=2^max(n-2r,0)$ and $S=ceil(5M_r/4)$. Across all rank-$r$ ternary linear systems the first positive weight is $M_r$, the second is $S$ if $r<n$, and the third is $max(S+1,ceil(21M_r/16))$ if $r+2<=n$. Each condition is necessary. For $r=0$ the only positive weight is $2^n$. No representation by a prescribed graph is assumed.

For instance, on eight bits with two independent equations the first three weights are 16, 20 and 21. A zero sum on a pair fixes both bits. For the other row use a second zero pair, a four-bit zero sum, or a six-bit sum of one. Free bits supply exactly the missing factors of two.

#sec[What changes with the field]
The one-extra-coordinate reconstruction in the open interval holds over every field, including for arbitrary nonzero values on the support. Boolean indicators strictly in this interval require characteristic three. Even allowing the nonzero values to change, the support of such a ternary indicator cannot keep the same degree bound in any other characteristic.

#key[Lean  ·  `Indicator.second_iff`  /  `Indicator.thin_iff`  /  #module("ThirdWeight")  ·  #ref("https://opengoat.com/c/pnp/t/6a982c0ac7f3d138b411985cebe922e856d5cf5fcedbe9e49282a8b8b310ea1f")[OpenGoat rank survey]]

#pagebreak()
#head[Sharp stability up to twice minimum]
Fix a signed ternary table $F$ of order $m$ with a pivot on $m$ bits. Set $M=2^m$. For a polynomial use its parity twist. Let $m+r$ be the affine dimension over $FF_3$ of the support. The integer $r$ counts extra independent directions after observing the pivot.

#note[
#claim[Dimension theorem.] Write $L(0)=0$, $L(1)=1/4$, and $L(r)=1-2^(1-r)$ for $r>=2$. Then
$ w >= (1 + L(r)) M. $
Any prescribed pivot extends by exactly $r$ further physical bits to an optimal affine representation. Even an arbitrary encoder into ternary scalars needs $m+r$ scalars if the decoder is affine.
]

#sec[The cost of each extra direction]
#let bar(r,v,a) = grid(columns:(54pt,1fr,67pt),gutter:7pt,align:(left+horizon,left+horizon,right+horizon),
  text(font:face,size:9pt,weight:700)[#r],
  box(width:100%,height:11pt,fill:pale)[#box(fill:sea,width:v*100%,height:11pt)[]],
  text(size:10pt,fill:ink)[#a])
#block(inset:11pt,width:100%,stroke:.5pt+rule)[
#grid(columns:(54pt,1fr,67pt),gutter:7pt,cap[Extra bits],cap[Minimum excess above M, as a fraction of M],cap[Total ratio])
#v(6pt)
#bar(1,.25,[$5 slash 4$])
#v(4pt)
#bar(2,.50,[$3 slash 2$])
#v(4pt)
#bar(3,.75,[$7 slash 4$])
#v(4pt)
#bar(4,.875,[$15 slash 8$])
#v(4pt)
#bar(5,.9375,[$31 slash 16$])
#v(4pt)
#bar(6,.96875,[$63 slash 32$])
]
For $k>=1$, below $(2-2^(-k))M$ the support is described by affine decoding equations together with one polynomial nonzero test of degree at most $k$ on at most $m+k$ retained bits. The projection preserves signed order and the affine decoder transfers it back. The polynomial has at most $sum_(i=0)^k binom(m+k,i)$ possible coefficients.

#sec[Why the steps cannot move]
For each $r>=2$ exchange $r$ positions of a degree-$d$ monomial $X_D$ to obtain $X_T$, with $m,d>=r$. Take $f=X_D-X_T$. The two faces have size $M$ and meet on $M/2^r$ points. Their intersection cancels. In every direction outside the common pins an entire edge remains. These edges force dimension $m+r$. This example has signs.

At exactly $2M$, even indicators can need every coordinate. On $2m+1$ bits let a selector choose which of two disjoint $m$-bit groups must be all ones. The degree is $m+1$. Every direction again has an edge. One selector followed by a conjunction in either branch still describes the set succinctly. The lower bound concerns affine decoding.

Indicators attain the first three steps. At $7M slash 4$, the seven integers 127, 112, 76, 62, 61, 43 and 23 read as seven-bit words have indicator degree five over $FF_3$. Here $m=2$, and the affine dimension is five. The question for larger $r$ remains open.

#key[Lean  ·  #module("StabilityScale")  /  #module("ExchangeScale")  /  #module("TwoFaces")  ·  #ref("https://arxiv.org/pdf/1810.02296#page=9")[Related binary trade bound, Proposition 17]]

#pagebreak()
#head[How dimension consumes the excess]
A signed table turns affine readings into a vector space of functions $F g$. The kernel consists exactly of readings vanishing on the support. Its image has dimension one plus the affine dimension. Projecting each reading onto its signed cell prediction separates the constants and pivot bits from a centered subspace of dimension $r$.

Centering is linear and kills constants. Since the affine readings are generated by constants and physical bits, the centered versions of the bits span the centered subspace. Choose a basis among those versions and put the corresponding bits beside the pivot. Adding back their affine predictions recovers every physical bit. Conversely, an affine map from $s$ scalars has image of affine dimension at most $s$. This explains the exact parameter count.

#sec[The stronger inequality needed for induction]
Let $V$ be any $t$-dimensional subspace of the centered weighted readings. Suppose its tables all have order at least $m+j-1$, with negative orders understood as vacuous. The proof establishes
$ w-M >= 2^j M L(t). $
Taking the full subspace at $j=0$ gives the dimension theorem. The shift $j$ matters because a reading which disappears on one side of a split retains its full order on the other side.

#gridtab((.85fr,2.45fr),
 cap[Ingredient],cap[Role in the proof],
 [Joint support],[Over any field, $t$ independent tables of order at least $b$ collectively use at least $(2-2^(1-t)) 2^b$ points for $t>=1$. Split on a varying bit and count the image on one side and the kernel on the other.],
 [Low dimension],[For dimension at most three let $r_i$ be the dimension at order $m-1+i$ or higher. The stronger cost $(r_0+r_1+2r_2+4r_3)M<=4(w-M)$ controls small losses of dimension.],
 [High dimension],[On splitting a pivot bit, suppose the smaller image has dimension $s=t-a$. The other side contains $a$ kernel directions at one higher relative order. For $a>=3$, use $L(s)+2L(a)>=2L(t)$.],
 [Boundary case],[For the empty pivot a high-dimensional space near twice the ordinary minimum forces balanced halves. A full half supported by $F g$ at order at least two has zero total $F$-mass there, by pairing with $g$ and using $g^2=1$ on its nonzeros. Both halves cannot do this.])

#sec[A tempting shortcut fails]
It is tempting to add all the dimension losses separately. A high-order direction can split into lower-order pieces that both lie in the same space. Then the kernel contributions overlap. The low-dimensional proof tracks the cell pairings of these pieces. In the case of one or two lost directions, these extra estimates pay for the overlap that a dimension count misses.

A six-point example tests precisely this failure. Number four-bit inputs from zero and take masses $+1$ at 0, 4 and 11, and $-1$ at 1, 6 and 9. Use the low bit as pivot. Multiplying by the sum of bits 2 and 3 gives order two. Its restrictions are the two individual weighted bits, each of order one. The profile $(3,3,1,0)$ gives equality in the low-dimensional bound.

#key[Lean  ·  `Filtration.Family.uniform`  /  `Filtration.Family.bound`  /  #module("HalfRank")  ·  #ref("https://arxiv.org/abs/1706.02114")[Generalized Hamming weights]]

#pagebreak()
#head[Which signs can an indicator reproduce?]
A signed example supplies a witness set and a sign at each witness. Can one attach extra bits so a Boolean indicator on the enlarged space has exactly those signs after the parity change? We allow an affine map in each direction on the two supports, including maps which cease to be Boolean elsewhere.

#note[
#claim[Sign criterion.] On the support $S$, list every affine reading over $K$ taking values in $\{0,1\}$ there. Treat its column of values as a vector over $FF_2$. For $K$ of characteristic different from two, the desired signs are realizable exactly when the binary column marking the negative entries belongs to the binary span of the listed columns.
]

Necessity follows because physical parity is the sum of the output columns modulo two. For sufficiency, keep all input bits and subtract their parity from the target. Realize the remainder with a subset of a column basis. This uses at most $|S|$ extra bits. Both affine maps preserve order on the signed masses. A failed test gives a subset of witnesses with an odd number of negative signs but even sum on every legal column.

#sec[When the original bits suffice]
Enlarge $S$ to all Boolean words where every legal reading remains Boolean. This includes the degree-two closure of $S$, since $h(h-1)$ vanishes on $S$ for each reading $h$. If all witnesses lie in one connected component under single-bit flips in this larger graph, every legal column is binary affine on $S$. Along an edge a nonzero slope forces a toggle. Subtract the corresponding binary linear form and the remainder is constant along paths. In this case pins and copies suffice whenever any affine encoding works.

#sec[Six points defeat every affine recoding]
In the difference-of-faces example take $m=d=r>=3$. After complementing coordinates, the accepted words are the nonempty subsets of one of two disjoint $r$-element blocks. The missing origin lies in the enlarged graph. On either block a quadratic cannot be nonzero at just that point.

Take the first two singletons and their union in each block. This set of six has even sum on every binary affine column. The signed difference after parity has three negative entries there. Thus extra affine bits can never supply the required signs.

#sec[Even changing the signs cannot save the degree]
For two such blocks over $FF_3$, any affinely equivalent indicator on $N$ bits has degree at least $N-1$. More generally, use $t$ disjoint nonempty blocks, at least one of size three or larger. Order $b>=2$ is attainable exactly when $t=0$ in $K$ and every block has size at least $b$. The parity sum of a full block must vanish, by testing one private bit. Deleting its origin then costs one common sign per block. The ordinary coordinates attain the bound when those signs cancel.

The dimension condition is sharp. For two blocks of size two, let $a,b$ count the selected positions in each block. Appending $a+b-1$ and $a-b-1$ modulo three realizes the signed difference with order two. Both outputs take value 2 at the missing origin, which breaks the connectedness argument.

#key[Lean  ·  #module("SignGraph")  /  #module("ConnectedSigns")  /  #module("PuncturedDegree")  /  #module("PuncturedCopies")]

#pagebreak()
#head[Four witnesses can settle the sign question]
#note[
#claim[Sharp density threshold.] Suppose $K$ has characteristic different from two and more than $11/16$ of the words are witnesses. Then a sign pattern is realizable precisely when every four witnesses with bitwise XOR zero have an even number of negative signs. One failing quadruple rules out every affine recoding.
]

#sec[Why the coefficient field disappears]
For a legal affine reading $h$, the support of $h(h-1)$ consists of its errors, the words where its value ceases to be Boolean. This set has density below $5/16$. The first gap for degree two forces density at most $1/4$.

Call a direction active when its slope is nonzero. On a square with both directions active at least one vertex is an error. Indeed, four good vertices would require parallel edges to toggle in opposite senses, contradicting their identical nonzero slope. By averaging, every such square therefore has #emph[exactly one] error.

At a good vertex subtract the parity of the active inputs from the output bit, modulo two. This difference is constant along good edges. Choose an active direction $i$ and group vertices in pairs along $i$. Use the difference at either good endpoint of a pair. An active move in another direction always has a good edge joining the two pairs. An inactive move leaves both values unchanged. Thus the difference is constant across the cube. With at most one active direction the conclusion is immediate.

Every legal reading is therefore binary affine on the witnesses, and so is any realizable sign column. The converse follows by keeping or duplicating each bit and adjusting the constant with a pin.

#sec[Why four suffice]
For a binary affine column, equal displacements give equal differences. Conversely suppose the four-word test holds. The difference on any witness pair then depends only on the XOR of its endpoints. Any two displacements $a,b$ can be walked consecutively inside the witnesses. Indeed, the witness set and its translates by $a$ and $b$ have a common point since each has density above $2/3$. The path proves that differences add. The sign column is binary affine. The four-word test is the #ref("https://arxiv.org/pdf/2002.11667#page=2")[Freiman homomorphism condition] on this dense set.

The solver reads one edge per direction. A wrong difference can be split along a two-step path until two pairs with equal displacement disagree. Tests on all 2,517 four-bit supports above the cutoff returned 80,693 realizations and 51,043 four-word certificates across the tested sign patterns.

#sec[Where the shortcut fails]
Take $g(x)=|x| mod 3$ on four bits. Its eleven witnesses have weights one, two or four, and $g-1$ is a legal reading of the negative sign. Yet $1111,1100,0010,0001$ have XOR zero and exactly one negative sign. At equality the four-word shortcut would reject a realizable table.

#sec[Two pieces can force a missing sign]
On any affine cube with more than $3/4$ witnesses, every legal reading remains Boolean everywhere by the degree-two minimum. For a realizable sign column, extend each reading in its binary sum by the bit indicating a nonzero value. The sum is affine on every such cube. A binary affine guess matching live signs on more than half of #emph[all] parameter words is therefore forced throughout its cube. Predictions must agree even if every point where the cubes intersect is missing. The two punctured pairs on page 6 show why $3/4$ itself fails.

#key[Lean  ·  #module("DenseReadings")  /  #module("FourSigns")  /  #module("DenseSigns")  ·  #ref(topic.replace("/tree/","/blob/")+"/sign_code.py")[Constructive solver]]

#pagebreak()
#head[From extension sets to weighted inference]
Give position $i$ two weights $w_i (0), w_i (1)$ in a commutative semiring. The weight of a word is their product and the mass of a set is the sum of its word weights. For independent biases $p_i$, use $(1-p_i,p_i)$. A fixed observation sets the incompatible weight to zero. Dividing by a positive evidence mass gives a conditional probability. In the zero-mass case a posterior has no probabilistic meaning.

#sec[The composition law]
For each copy block $j$, let $v_j (b)$ be the product of its physical weights with all inversions applied at latent value $b$. Multiply the pinned weights separately. Composing two copy maps collects weights in the opposite order. Injectivity on valid latent words is what makes this a count of physical witnesses.

For check columns $c_j$ in any commutative additive monoid, use formal basis elements $[a]$ satisfying $[a][b]=[a+b]$. The coefficient of $[a]$ in
$ product_j (v_j (0) [0] + v_j (1) [c_j]) $
counts exactly the latent words of sum $a$. Disjoint groups compose by multiplication. Simultaneous checks use a product monoid, which can have exponentially many states. A single ternary sum uses three states. A forward and backward scan also computes every one-bit marginal. This is a specialization of the #ref("https://arxiv.org/abs/1301.3847")[arithmetic-circuit approach to inference].

#note[
#claim[Inference theorem.] For $rho<7 slash 4$ over $FF_3$, support mass admits a linear-size circuit over a commutative semiring after the structure has been compiled. The circuit handles independent weights on every original bit. Its shape does not depend on the weights.
]

#sec[Why the output bits matter]
Retain at most $m+2$ inputs. If all outputs are pins or copies, collect their weights. With two extra inputs the remaining quadratic nonzero test has density below $7 slash 16$. Its mixed matrix across every cut has rank at most seven. There are at most $3^8=6,561$ signed continuations, including the constant term.

If an output is genuinely affine, choose two of its nonzero slopes. Some setting of these two bits always makes the output take the forbidden value 2. At that setting the quadratic vanishes. The contribution of the remaining bits to the output, together with the two mixed slopes of the quadratic, determines the whole continuation. This leads to conditioning on at most six input bits and three ternary sums. The result has at most $2^6 dot 3^3=1,728$ branches of 27 states each.

These constants are ceilings. In a finite check on 512 inputs with two additional residue outputs, two fixed bits and ten branches sufficed. Independent scans confirmed the 817-bit weighted count.

#sec[At exactly three halves]
At $w=3M slash 2$ all witnesses split into at most 24 disjoint branches with at least $m-4$ common free labels. Each output depends only on the branch or copies a free bit with a fixed polarity. One product of free weights serves every branch. A twelve-bit example needs all 24 branches. The upper bound is in #module("TernaryEndpoint"). The example is verified by `check_golay.py`.

#sec[Where the bounds stop]
The Lean development proves the decompositions and the counting identities. The size estimate follows by counting transitions in each scan. It excludes the cost of discovering the structure from a given input representation and of arithmetic on growing numbers. A compact polynomial test of degree three or higher alone gives no such inference guarantee.

#key[Lean  ·  #module("MarginalQuery")  /  #module("SparseProjection")  /  #module("QuadraticInference")  ·  Python  ·  `affine_inference.py`]

#pagebreak()
#head[When does counting witnesses change the answer?]
For a ternary table as on page 4, call an assignment to the pivot a world. Each world $y$ has a positive number $k(y)$ of extensions. Give the world one vote or give each of its witnesses a vote. In either case multiply by the world's prior weight. Can this choice change the probability of a Boolean query $q(y)$?

#note[
#claim[Two fair coins suffice below three halves.] If the answers ever differ for independent priors on the pivot, fix all but one or two of the pivot bits and make the rest fair. Some such test changes the probability by exactly $1 slash 6$ or $1 slash 20$.
]

#gridtab((1.12fr,.85fr,.85fr,2.4fr),
 cap[Visible bits],cap[Query],cap[Count],cap[Four bits summing to zero modulo three],
 [00],[Yes],[1],[Only hidden pair 00 works.],
 [01 or 10],[No],[1 each],[Only 11 works in either case.],
 [11],[No],[2],[Both 01 and 10 work.])
Ask if the first two bits are both zero. No edge reveals a bias. On each edge the query or the count is constant. On the full square one world out of four says yes, yet only one witness out of five says yes. This proves sharpness.

#sec[The smallest conflicting face]
Our #ref(repo+"tools/witness-weights")[earlier conditioning theorem] says that agreement for all product priors is equivalent here to having no input that influences both functions. Each influence may be witnessed at a different assignment. The new proof uses Bennett's extension cardinality on every pivot cell.

Choose a smallest face with a shared influence $i$. There is just one edge parallel to $i$ where $q$ changes, and just one where $k$ changes. Such edges must be opposite in every other bit, since an agreement would let us fix another bit. Write $Delta q$ and $Delta k$ for the two differences, oriented from zero to one. The two halves are unbiased, so expanding the sums on this $N$-point face gives
$ N sum q k - (sum q)(sum k) = Delta q dot Delta k. $

#sec[Why the support bound enters]
The top coefficient of $k$ on the face is $plus.minus Delta k$. With $r$ extra retained bits, $k$ counts nonzeros of a degree-$r$ polynomial over the extra bits. Modulo $3^j$ its degree is at most $2j r$ by #ref("https://arxiv.org/pdf/2201.02763#page=16")[cyclic finite differences]. Take $3^j>=2^r$ so the difference survives. This bounds the number of free bits by $2j r$.

Below three halves $j=r=1$ suffices. The doubles are an affine level set, so in the changing direction no edge has two doubles. Hence $sum k=N+1$ and the probability gap is $1/(N(N+1))$. At twice minimum the selector on page 4 gives a count of one everywhere except the all-ones world. Asking about the opposite world requires all $m$ bits free. Finding the right pins is a separate computational problem.

An independent check paired every Boolean query on three bits with every count table taking values in $\{1,2,3\}$. Among 1,679,616 pairs, 14,532 were safe under every product prior and 96 required all three fair bits. These tables need not come from low-degree witnesses.

#key[Lean  ·  #module("WitnessProfile")  /  #module("ExtensionMoment")  /  #module("OppositeCorners")  ·  Python  ·  `fair_faces.py`]

#pagebreak()
#head[Two ways an easy count can become hard]
#sec[Change the order of observation]
Suppose we split a word into a prefix and suffix. Index a matrix by the two partial words and put a one exactly at accepted pairs. If each witness has a key such that splicing a prefix from one witness to a suffix from another works exactly when their keys agree, the matrix has one rectangle for each key. The rectangles have disjoint row and column sets. One representative per key exhibits an identity submatrix. Thus the rank over every field is exactly the number of realized keys.

For copies with one additive check, the key consists of the shared labels and a partial sum. For a ternary check of at least four labels, the optimal maximum rank over all cuts of a physical ordering depends only on the number $b$ of checked labels occurring more than once.

#gridtab((2.3fr,1fr,1fr,1fr),
 cap[Repeated checked labels],cap[0 to 2],cap[3 or 4],cap[5 or more],
 [Best maximum rank],[3],[4],[6])
Make three copies of each of $m+2$ labels and require five to sum to one. The best ordering uses six states. Put one occurrence of every label on one side and the rest on the other, and the rank rises to $5 M slash 4$. Each witness now has a unique key. This exponential difference survives evaluating two distinct independent bias choices per bit, because each local change of basis is invertible. See #ref("https://doi.org/10.1109/18.749021")[rectangular codes] and #ref("https://arxiv.org/abs/0705.1384")[trellis complexity] for context.

#sec[Change the field and the bias]
Over $FF_2$ a minimum support can be a systematic binary linear code. A uniform probability is immediate from the dimensions. Fix any other rational common bias strictly between zero and one. A single exact probability now suffices to recover the number of independent sets of a graph, even if every output is an XOR of at most three inputs and the columns are distinct, nonconstant and never complements.

Write the bias $b slash (a+b)$ in lowest terms. With a switch $s$ and vertex bits $x_i$, output $s$, each $x_i$, and $s+x_i$. For every edge use the three pairwise differences on $(s,x_i,x_j)$. Each test $t$ is represented by fresh $(u,u+t)$. Summing out $u$ contributes $a^2+b^2$ for a zero and $2a b$ otherwise. Repetition and two additional switch tests isolate precisely the independent sets by an integer remainder. The Lean proof gives the exact decoder including the even-modulus case.

More explicitly, take $k=floor(v slash 2)+1$ repetitions for $v$ vertices and $e$ edges. Set $B=a^2+b^2$, $C=2a b$. For $N$ outputs let $W$ be the exact probability multiplied by $(a+b)^N$, and $I$ the number of independent sets. The identity is
$ W/B^(e k) equiv b (a b)^v C^(2 (e+1) k) I quad (mod B^(2k)). $
The odd part of $B$ exceeds one and is coprime to the multiplier. Its $2k$-th power exceeds $2^v$, so this congruence determines $I$.

#note[The hardness interpretation uses #ref("https://doi.org/10.1137/0212053")[classical counting complexity] and the polynomial bit lengths of the construction. It concerns exact biased counting. It leaves decision and approximation separate. #ref("https://arxiv.org/abs/0704.3683")[Weighted Boolean counting] provides broader context.]

#key[Lean  ·  #module("Triplicate")  /  #module("BernoulliReduction")  ·  Python  ·  `check_order.py` and `check_binary.py`]

#pagebreak()
#head[Which coefficients must be observed?]
Supply one leading monomial $D$ of degree $d$ and its nonzero coefficient. The unknown ternary polynomial has support size at most $B$. Each probe reads one multilinear coefficient. Class $(a,b)$ removes $a$ positions of $D$ and adds $b$ others. Its size is $binom(d,a) binom(m,b)$.

#note[
#claim[Exact fixed set.] A unique least set suffices to recover every signed value. Each member is necessary even for recovering the support with the leading coefficient fixed to one. The claim is about information. It places no limit on the computation between probes.
]

#gridtab((1.1fr,2.1fr),
 cap[Budget],cap[Mandatory classes, ignoring empty classes],
 [$M<=B<5M slash 4$],[$(1,0)$ and $(1,1)$],
 [$5M slash 4<=B<3M slash 2$],[Also $(2,2)$],
 [$3M slash 2<=B<2M$],[$(a,a)$ and $(a,a-1)$ for $1<=a<=min(r,max(3,m))$, where #linebreak() $r=1+floor(log_2(M slash (2M-B)))$],
 [$2^k M<=B<2^(k+1) M$, $k>=1$],[Every coefficient from degree $d$ through $d-k$ except $D$. Apply the threshold below to degree $d-k-1$.])
For the last row, class $(k+1+b,b)$ enters precisely at
$ B >= (2^k + 1)M - M/2^b + epsilon. $
The correction $epsilon$ is one when $k=1$ and $b=m>=3$. It is zero otherwise. For $B<M$ the promise is empty.

#sec[Why that one witness matters]
Let $W$ count changed values between two possible answers. Once the full layers agree, $W>=2^(k+1)M$ if the tables differ. At the first disagreement, minimizing $b$, a changed pivot cell needs at least $L=2^(k+b+1)$ hits of the difference. Unchanged cells cost both inputs a witness. Thus $2B>=W+2(M-W/L)$, giving the threshold without the correction.

At the exceptional boundary, the only way to save the last unit forces a Boolean quadratic taking value one on half the cube plus or minus one point. This is impossible in dimension at least four. A selector between two residue checks gives a cubic that does achieve the required count when $k>=2$. The full argument appears in #module("QuadraticBalance") and #module("CubicBalance").

#sec[Adaptive probes behave differently]
Below three halves, adaptive interpolation takes at most $m d+2d$ additional reads. At three halves, consider counting on the reference monomial and its double exchanges. Each exchanged polynomial differs from the reference in only one answer. The required numbers of reads are at least
$ N=binom(d,2) binom(m,2) quad "for deterministic counting," quad ceil(N/2) quad "for success ≥ 2/3 per input." $

For $d=m=10$ the double exchanges alone number 2,025. Fixed recovery already requires all of them at five quarters, while adaptive interpolation needs at most 120 reads below three halves. At three halves the deterministic counting lower bound reaches 2,025 even with a common witness supplied.

#key[Lean  ·  #module("AllProbes")  /  #module("ProbeCount")  ·  Python  ·  `probe_schedule.py` and `probe_recovery.py`]

#pagebreak()
#head[What can a reasoning system discard?]
A constraint has a name, a priority and a predicate. For each assignment in a domain, report the first $k$ names whose predicates fail. Equivalently, report the first failure after any deletion of fewer than $k$ names. To recover the list, delete the answers already received, one by one.

#sec[An exact summary under merging and conditioning]
Let $C(D,k,S)$ collect the names that appear in some report on domain $D$ for family $S$. Each name in this set is necessary. Keeping these names preserves all answers. For $k>=1$ this preserves the solution set and all weighted masses after permitted deletions. The following laws also hold for overlapping input families, with consistent priorities,
$ C(E,l,C(D,k,S)) = C(E,l,S) quad (E subset.eq D, l <= k), $
$ C(D,k,C(D,k,S) union C(D,k,T)) = C(D,k,S union T). $
A chain has one assignment per name which fails that name and passes every earlier one. The new names added at each depth form a chain. Conversely, $k$ consecutive copies of each chain element force every name to appear. Thus the worst size is exactly $k$ times the maximum chain length.

#sec[A sharp dichotomy at three halves]
Take a nonconstant predicate accepting the support of a ternary polynomial with $rho<=3 slash 2$. Allow constants, repetitions and negations of input variables when using this predicate. Either its support on the cube is cut out by affine ternary equations, or one instance realizes NAND. If three corners of a square satisfy affine equations, so does the fourth. This makes the alternatives exclusive. The converse uses the small-support decomposition and finite certificates for its exceptional quadratic forms.

#gridtab((1.33fr,1.05fr,1.4fr),
 cap[Predicate on N variables],cap[Common solution],cap[Unrestricted],
 [Affine case],[$k N$],[$k(N+1)$],
 [NAND case],[$k(N+binom(N,2))$],[$k(1+N+binom(N,2))$])
The table gives exact maxima. A triangular evaluation matrix bounds the chain length by the number of available monomials. A common solution saves a constant direction. Pins and negative clauses realize matching chains.

#sec[The seven-point boundary]
The seven words on page 4 admit affine equations using two fields together. No single field works, and no signed substitution realizes NAND. Here the exact maximum with a common solution is $k(2N-ceil(log_2(N+1)))$. Each new distinction between previously indistinguishable coordinate columns increases rank in both fields. The number of column classes can at most double at each step. This explains the logarithmic saving.

For a small example of the second case, accept when the sum of four bits differs from two modulo three. Pinning the last two bits to zero gives NAND on the first two. The defining affine function has ten nonzero values, so this is a signed example at five quarters. A Boolean indicator strictly below three halves always lies in the affine case.

#key[Lean  ·  #module("CornerMinor")  /  #module("PriorityMaximum")  /  #module("SevenMaximum")  ·  #ref("https://arxiv.org/abs/1809.06171")[Polynomial sparsification]  /  #ref("https://arxiv.org/abs/2609.17914")[Chain length]]

#pagebreak()
#head[Which Hamming layers force a polynomial zero?]
Given weights $E subset.eq \{0,...,n\}$, let every polynomial of degree at most $d$ over a field of prime characteristic $p$ vanish on the corresponding Hamming layers. At which further weights is vanishing forced? This is the finite degree-$d$ Zariski closure problem of #ref("https://arxiv.org/abs/2111.05445")[Srinivasan and Venkitesh, Question 1.4].

#note[
#claim[An unrestricted criterion.] For each target $j$ try $s=0,...,min(d,j,n-j)$. One increase of rank in the following tests means $j$ is outside the closure. Every matrix has at most $(n+1)^2$ rows and columns. The criterion works at boundary layers, for all $n$, over arbitrary extension fields of characteristic $p$.
]
#sec[Exchange until the target is constant]
If a separating polynomial varies on the target layer, two adjacent words related by a single exchange give different values. Subtract the restrictions 10 and 01 at those positions. Degree drops by at least one, dimension by two and weight by one. Conversely multiply a smaller separator by the difference of the removed bits. After $s$ steps put $N=n-2s$, $D=d-s$, $J=j-s$ and $H=\{i in [0,N] : i+s in E\}$.

#sec[Compress the remaining Boolean cube]
Start at scale $w=1$ with $t=N$ bits. Set
$ c=max(0,floor((t+1) slash p)-1), quad a=min(t,p-1), quad b=t-a-p c. $
Append two slots of capacities $a,b$ and weight $w$. When $c>0$, repeat with $t=c$ and weight $p w$. Each box coordinate ranges from zero to its capacity. Write $W$ for weighted sum. Form the matrix
$ B(y,r) = product_i binom(y_i,r_i) space "in" space FF_p, quad W(r)<=D. $
Compare the rank of the rows with $W(y) in H$ to the rank after adding all rows with $W(y)=J$.

The transfer starts with a block of $2p-1$ bits. Binomial coefficients in that row never vanish modulo $p$. Averaging over each count and splitting into base-$p$ digits replaces $p$ bits by a single carry of weight $p w$. A deterministic surjection back to the box preserves degree and a selected nonzero value. This supplies actual separating polynomials.

A combinatorial version compares the largest sizes of minors nonzero modulo $p$. Each minor counts even minus odd perfect matchings of its bipartite graph, with $B(y,r)$ parallel edges. Elimination computes these sizes without enumerating matchings. Extension fields give the same criterion by applying a prime-field linear functional nonzero on the separating value.

#sec[Controls on symmetry]
At $p=3$, $n=4$, $E=\{3\}$, a degree-two separator at zero is $(1-x_1)(1-x_2)$. No symmetric quadratic works. Full-table tests through eight bits over four primes agreed with 32,776 separating degrees. Symmetric polynomials alone missed 5,457 minima.

The executable Lean solver and an independent truth-table elimination agreed on 3,336 entire closures through five bits. In one larger Python calculation with 80 bits the largest compressed grid had 972 points. Its separators were checked on sample inputs. The general guarantee comes from the transfer proof.

#key[Lean  ·  #module("ClosureAlgorithm")  /  #module("ClosureRanks")  ·  Python  ·  `layer_closure.py`  /  `check_separators.py`]

#pagebreak()
#head[What a read-once formula can expose]
Keep $c>=2$ leaves of a binary AND/OR tree as a distinguished block. Assign the other $n$ variables and observe the resulting Boolean function on the block. Each distinct function has a fibre of outside assignments producing it. The #ref("https://opengoat.com/c/pnp/t/782a146ba5721e332e9f5c584f51e03604e2fa309eca9459f665410c782e2e7c")[Nečiporuk block bound] is $2^c+1$. Here we ask when every outcome is attainable under additional restrictions.

#sec[How expensive is a single layer?]
Give every leaf its own variable with either polarity. Count the raw outside ones before negation. Some tree reaches the full bound inside some interval of weights $k,...,k+w$ exactly when
$ n>=c+1, quad n+w>=c+2, quad 3n+2w>=5c. $
Thus on a single layer the minimum is $ceil(5c slash 3)$ for $c>=2$. For the #ref("https://opengoat.com/c/pnp/t/94c016da6823b2c43fc8e380c6be7226575ff205526282d368a67885adbc6888")[three small cases], weights of exactly two suffice.

#gridtab((.75fr,.9fr,3.8fr),
 cap[Block],cap[Outside],cap[Example at outside weight two],
 [2],[4],[$(a or (b and x)) and (not c or (not d and y))$],
 [3],[5],[$(a and x) or ((b or y) and ((c and not d) or (not e and z)))$],
 [4],[7],[$(a or (not b and x) or (not c and y)) and$ #linebreak() $((d and not e) or (not f and z) or (not g and u))$])

#sec[Can all the outcomes have small fibres?]
With $n=c+1$ and every outcome present, the fibres are subcubes. The two constant fibres have dimensions adding to $c$. The minimum peak size is $2^ceil(c slash 2)$, giving 2, 4 and 4 for the #ref("https://opengoat.com/c/pnp/t/b24ddbc6dcda8d6f1964cbcfc4f6772a881212365dbb6a2c3165798f6180deb3")[same three sizes]. An alternating construction optimizes the entire distribution in the majorization order. A sharper stability statement concerns the expected fibre size seen by a uniform outside assignment. If it lies less than $3 slash 8$ above the optimum, the complete histogram is optimal. Equality in the gap is attained for every $c>=3$.

#sec[What if the branching gates are prescribed?]
After suppressing gates with block leaves on only one side, retain the ordered block tree. Charge one for each gate change into a monochromatic subtree containing a gate. If no such change occurs charge one overall. Write $q$ for this cost. The minimum number of outside occurrences for full observations is $c+q$. With $a$ outside occurrences and $b$ distinct outside variables one also needs $b>=c+1$ and $a+b>=2(c+q)$. One family attains the whole region for each possible $c,q$ with $c>=2$.

For instance, take $(((a or x) and (b or y)) and c) or (d and z)$. The block tree is $(x and y) or z$. The residuals are zero, one, $x$, $y$, $z$, $x and y$, $x or z$, $y or z$ and $(x and y) or z$. Four outside bits are necessary for nine distinct outcomes. This example attains the full bound with both gate types and without sharing or negations.

Direct enumeration by tree profile gives another control. With four block leaves and six outside leaves, zero of 33,456,783,360 ordered signed-outside trees achieve every outcome on one layer. At seven outside leaves the count rises to 2,119,680 of 726,490,152,960.

#key[Lean  ·  #module("SharpBand")  /  #module("CollisionGap")  /  #module("BlockRank")  ·  #ref("https://opengoat.com/c/pnp/t/a4363345cf7b36cc44f8d4c55368b329308159a9e3e0ef559d4f7ba7a0195acc")[Mixed-gate question]]

#pagebreak()
#head[Three descriptions of the same witness set]
Let $s$ disjoint groups of $m>=2$ bits each have one winning word apiece. The Tribes predicate accepts if any group wins. An event defined by fixing some physical bits is a subcube. Its independent probability is one product of literal probabilities.

#sec[The price of forbidding negative coefficients]
Let $F_0=0$, $F_1=1$, and $F_(i+2)=F_(i+1)+m F_i$. The following are exact minima over subcube representations of the same function.

#gridtab((1.85fr,1.35fr,1fr),
 cap[Representation],cap[Minimum],cap[5 groups, width 10],
 [Union with overlaps],[$s$],[5],
 [Linear combination over a field],[$2^s-1$],[31],
 [Nonnegative sum or disjoint partition, odd $s$],[$F_s+2m F_(s-1)$],[551],
 [Nonnegative sum or disjoint partition, even $s$],[$(m+1)F_s$],[—])
The signed formula follows from inclusion and exclusion with a matching rank lower bound. For the positive lower bound, assign weights on the product of each winning word and its Hamming neighbours. A two-sided recurrence makes every admissible subcube score at most one. A matching partition achieves the whole score. The interval construction builds on #ref("https://doi.org/10.1016/j.jcta.2009.07.008")[work on Stanley depth].

#sec[Independent products can share terms]
For independent products with a common width, the union and signed minima multiply. The other two minima remain equal to each other but can fall much further. For two width-$m$ factors of two groups each, separate compilation costs $(m+1)^2$. Joint compilation costs exactly $4m+1$. At $m=15$ this is 61 terms versus 256. For eight such factors the joint count is $61^4=13,845,841$ against $16^8=4,294,967,296$. These are exact counts derived from the formula, without constructing billions of terms.

#sec[An equation analogue]
Over $FF_3$ every support with $rho<=3 slash 2$ can be defined by affine equations and at most two quadratic equations in the original bits. One quadratic suffices below the endpoint. See #module("TwoEquations").

Consider the twelve five-bit words given in decimal by 1, 3, 4, 10, 13, 14, 16, 22, 23, 24, 27 and 29. Duplicate every bit. The resulting ten-bit indicator has degree seven and twelve witnesses. These points arise from a section of the #ref("https://arxiv.org/abs/1210.1926")[ternary Golay geometry].

With free affine equations, one valid quadratic necessarily accepts at least two extra points. Two suffice. For $r$ independent copies, even allowing quadratic cross terms, exactly $ceil(3r slash 2)$ quadratic equations are needed. With one fewer and no false negatives, there are at least $2^r$ false positives for odd $r$, and at least $6 dot 2^r$ for even $r$. The lower bound is attained for odd $r$ and for $r=2$.

The mechanism is a degree restriction on mixed terms. On the product of the individual affine closures, any valid quadratic is a sum of local valid quadratics. On certain invalid words these local values become sums of colours on triples. Separating the empty set from all triples costs degree three per block in those readings. Each ternary quadratic contributes at most two, giving $3r<=2t$ for $t$ equations.

#key[Lean  ·  #module("TribesRank")  /  #module("LinearProducts")  /  #module("ConferencePowers")  /  #module("TwoCopies")]

#pagebreak()
#head[What these bounds say about computation]
The useful question is which observations are allowed and what their answers cost. An extension count can be invariant under a change of representation that makes the observation problem much easier.

#sec[One algebra for comparing observation models]
For a finite state set, a field and a family of readings $V$, define degree $d$ or less as membership in the span of products of at most $d$ readings. This is the least increasing family of linear spaces containing constants at level zero and the readings at level one, with degrees adding under multiplication. Substituting readings of degree at most $e$ multiplies the degree bound by $e$.

A dual certificate for degree at least $d$ is a signed table pairing to zero with every cheaper product and nontrivially with the target. For every nonzero target of finite degree there is a certificate at its exact degree. Independent nonzero factors have exactly additive degree when all readings are local, by multiplying certificates. A joint observation can bypass the bound.

#sec[One promise, two different costs]
At the ternary minimum, supply a pivot of size $m>=1$, the empty witness and signed mass one in the empty pivot cell. Write $n=m+d$ with $d>=2$. Computation between queries is unrestricted.

#gridtab((1.1fr,1.52fr,1fr),
 cap[Access],cap[Goal],cap[Exact worst case],
 [Top coefficients],[Recover the entire indicator],[$m(d-1)$],
 [Membership],[Count witnesses with one specified outside bit set],[$2^(d-2)$],
 [Membership],[Same answer, success at least two thirds per input],[$ceil(2^(d-2) slash 3)$])
Single exchanges read off the copy blocks. In the membership model, the all-ones assignment on the pivot has an extension whose outside bits have even parity. The adversary can hide an even subset there by linking those bits to the same pivot coordinate. The requested bit splits the possibilities into two pools of equal size.

#sec[What is still needed for a general lower bound]
An argument about arbitrary algorithms would need to simulate the target computations by the permitted observations with a controlled cost. It must account for preprocessing, discovering a pivot, adaptive choices, shared intermediate results and outputs assembled across many observations. For an average-case claim it would also need a distributional argument that survives these transformations.

The sharp cut example on page 10 is a test of such a simulation. An ordering chosen by the algorithm can bring exponential width down to six. Any claim that charges the bad cut to every algorithm must explain why the good order is unavailable. The same issue arises for local versus joint readings.

#key[Lean  ·  #module("ObservationDegree")  /  #module("ObservationDual")  /  #module("ObservationTensor")  /  #module("OneBias")]

#pagebreak()
#head[Why 35 signed faces cannot represent parity]
On a sign cube write $chi_n=X_1 dots.c X_n$. For a word $z in \{0,1,-1\}^n$ put $P_z=product_i (1+z_i X_i)$. A word fixing $t$ signs gives $2^t$ times the indicator of its face. The #ref("https://opengoat.com/c/pnp/t/41b74bf04ce1ef622e53f5925c67f2441f66765811487ee94dcc18b600f8fb2f")[seven-site OpenGoat question] allows arbitrary rational coefficients, including negative coefficients, and overlaps.

#note[
#claim[Exhaustive result.] At least 36 distinct words are needed for $chi_7+c$ at every rational shift $c$ outside $\{-3,-1,1,3\}$. This includes parity itself. Whether 36 suffice is left open here.
]

For a monochromatic partition, every face would have to be a singleton. That argument fails for signed sums. Already $X_1 X_2=-1+2[+ +]+2[- -]$ uses three faces. #ref("https://arxiv.org/pdf/math/0702773#page=16")[Basu, Bhatnagar, Gopalan and Lipton] give a lower bound even for sign agreement. At shift zero their induction, rounded up after each step, gives 27. Equality to the target lets us retain much more information.

#sec[What survives deletion?]
Apply $L_a (1)=-a$, $L_a (X_i)=1$ at one site, for $a in \{0,1,-1\}$. This sends the target to $chi_(n-1)-a c$. The allowed shifts are closed under this operation. Each word with symbol $a$ disappears. Each surviving word loses that site and its coefficient is multiplied by $z_i-a$. The three deletions together count each word twice.

#gridtab((.65fr,1.08fr,1fr,2.4fr),
 cap[Sites],cap[Minimum],cap[Sets at minimum],cap[Sets one above minimum],
 [3],[5],[2],[624],
 [4],[9],[690],[147,432],
 [5],[14],[1,360],[630,800],
 [6],[23],[600,240],[Unneeded])
Each row counts distinct sets working at some allowed shift. Extending #ref("https://opengoat.com/c/pnp/t/60e811ed83389019610b26fc62c68c9b05822d703b60eecbee7611f7a374bc2e")[Nithuya's projection search], delete a most frequent symbol per site. For 23 words the survivors number at most 15. We need the whole layer above the five-site minimum, including multisets with one repeat. Once some deletions are known, any undiscovered word must carry all the deleted symbols at those sites. This determines exactly which parts of the next projection must agree.

Test the surviving candidates by elimination on monomial coefficients modulo $2^61-1$. At six sites each symbol occurs at most nine times at each site. Thus at most 108 entries across the words are nonzero. Each contributes a factor $sqrt(2)$ to the product of column norms. Hadamard's inequality bounds even the minors with an exceptional target by $sqrt(10) dot 2^54$, smaller than the prime. The rank tests are exact over the rationals.

#sec[Compare coefficients on the overlap]
With 35 words each site must have frequencies 12, 12, 11. The two length-23 deletions have no repetitions and unique coefficients by minimality. Each of the 11 words with the third symbol $h$ survives deletion of $a$ and of $b$. Its coefficients are scaled by $h-a$ and $h-b$. Their ratio must therefore be $-1$ or $2$ up to order. The catalogue has 50 orbits under signed permutations. Testing a representative on the left against every labelled set on the right gives maxima 10 and 9. Even granting a free match at the constant word and ignoring shift compatibility gives these same upper bounds. At shift zero the exact maxima are 9 and 8.

#key[Computer-assisted proof  ·  #ref(topic+"/signed-faces")[Search, rank bounds, 50 certificates and two independent pair checks]  ·  C++ and exact rational Python. The next page gives a different final step in Lean.]

#pagebreak()
#head[The same obstruction by counting twice]
The 50 six-site representatives on page 17 let us finish with a count that avoids every pair comparison. Call a deletion #emph[tight] if it leaves 23 words. A projection collision would give a shorter representation, so the resulting set belongs to the six-site catalogue. The width of a word is its number of nonzero symbols.

#gridtab((1.1fr,.9fr,.9fr,1.3fr),
 cap[Six-site orbits],cap[Width 6],cap[Width 3],cap[Width 4 or 5],
 [47],[8],[8],[0],
 [3],[16],[0],[0])
One more fact is needed. Every minimum six-site support for shift zero includes the constant word. In particular this holds on every tight deletion of symbol zero, because that deletion kills the shift.

#sec[Which widths survive?]
Suppose at most 35 words suffice at seven sites. Each site has two tight deletions. Every word survives at least one of them. A width-four word would still have width four if we removed a zero site. A width-five or width-six word would project to width four or five on removing a nonzero site. Thus each word has width at most three or is full, of width seven.

Let $F$ count the full words and $T$ the words of width three. At every site, some deletion of a nonzero symbol is tight. Its full projections must come from full words carrying the opposite symbol at the site. There are at most twelve of those. So the first row of the table applies. Its eight triples come from the original triples avoiding this site. Each triple avoids four sites. Therefore $4 T <= 7 dot 8$.

Also $F<=16$. Take one site. If deleting zero there is tight, its projections include all the full words. Otherwise the two deletions of nonzero symbols are both tight, and the full words split between them.

#sec[One extra count at a singleton]
Count nonzero entries of the seven-site array, counting the lone nonzero of a width-one word twice. Every column contributes at least 24. Indeed it contains at least 23 nonzeros. If there are exactly 23, deleting zero is tight, so the constant word is among the projections. This can only arise from a width-one word supported at the column.

#note[
#claim[Count by rows instead.] Each row now costs at most two, plus one more for a triple or five more for a full word. This is incompatible with the column count.
$ 168 = 7 dot 24 <= "total" <= 2 dot 35 + T + 5 F <= 70 + 14 + 80 = 164. $
]
The extra count is decisive. Without it the column lower bound would only be 161. It costs nothing on the upper side because a singleton still fits the budget of two per row.

#key[Lean  ·  #ref(topic.replace("/tree/","/blob/")+"/signed-faces/SevenSites.lean")[SignedFaces.seven_sites] proves the implication from the projection conditions. The #ref(topic+"/signed-faces")[finite enumeration and certificate checks] establish those conditions separately.]

#pagebreak()
#head[Provenance, verification and open questions]
#sec[What each method contributed]
#gridtab((1.22fr,2.7fr),
 cap[Starting point],cap[Development in these proofs],
 [Extension counting],[The Bennett and Goertzel perspective motivates retaining what can follow each observation. Signed moments, rank and reconstruction carry the proof obligations here.],
 [Finite-grid codes],[The minimum bound and the OpenGoat first residual give the starting distance. Comparing cell pairings yields the next gap and an inverse theorem for ternary indicators.],
 [Binary trades and generalized weights],[A similar rank envelope occurs in binary trade theory. The filtration here works directly with ternary signed mass and controls dimension after arbitrary pivot choices.],
 [Duality and affine interpolation],[Linear separation and binary elimination are classical. Combining them gives the exact sign criterion. Six explicit witnesses exclude an entire family of affine indicator recodings.],
 [Symmetry and binomial matrices],[Exchange derivatives and digit carries give a closure algorithm without restricting the starting layers. The box formulation yields concrete separating polynomials.])
These statements describe the contribution of the development. Priority in the research literature has not been established.

#sec[Checking the results]
The #ref(topic)[proof guide] links the hypotheses, formulas, Python experiments and build commands. In a configured MeTTapedia Lean project with the pinned Mathlib dependency, run
```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py
```
This rebuilds the audited sources in isolation, checks named declarations against an axiom allowlist of propositional extensionality, classical choice and quotient soundness, and invokes a fresh kernel replay. The first gap also has a standalone export for the #ref("https://opengoat.com/c/pnp/t/96314042c9e2aab61a32c6fe84261a1b03228a0f87b6e612ff97993d0d3156a9")[OpenGoat certificate statement]. That task already had a verified proof by hansontang.

The main theory has 415 proof modules and 48 audit files with 2,386 named checks on 2,385 distinct declarations. The scan in `AllAxioms.lean` checks all 8,936 constant entries in those 415 modules, including generated declarations. The incidence argument on page 18 has a separate Lean file and fresh kernel replay.

The 45 Python checks recompute small instances by independent methods. On 6,650 nonzero signed ternary tables through three bits, 3,154 worked with pins and copies, 144 needed extra affine readings, and 3,352 admitted no realization. On four-bit quadratics of weight seven, 2,160 of 2,800 tables up to scale had an obstruction. The general theorems do not depend on these counts.

#sec[Three questions left open]
Can Boolean indicators attain every higher step of the affine dimension bound with a different support? Does efficient weighted inference extend above seven quarters under a useful structural promise? For even numbers of copies greater than two, what is the least one-sided error with one fewer quadratic equation?

#key[Research status  ·  Lean results, finite experiments and arithmetic cost analyses have distinct scopes. This work does not establish a separation of P and NP.]
