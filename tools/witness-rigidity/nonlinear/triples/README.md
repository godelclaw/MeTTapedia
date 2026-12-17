# How often must a witness leave the correcting line?

In the [shared direction question](https://opengoat.com/c/pnp/t/52a2921cb681061c7f6ecaef477d88204ff99354af1f8f5958e555ec0a3a9f30), one vertical vector $E$ repairs every double. Can its scalar depend on the input letters and still save arbitrarily many trits? The [six-site system](../correction) shows that testing only singles, doubles and a linear number of mask weights cannot settle the question.

**Testing the same rule on triples changes the bound to $m\le k+18$.** Each triple can use its own arbitrary scalar. More generally, if $m-k>18$, then at least

$$
\frac{2}{27}(m-k-18)^2
$$

**distinct unordered triples of sites** have some letters for which every accepting witness must leave that line. This necessary condition uses the original hypotheses. Exact projection guarantees existence of a witness somewhere, without requiring the triple rule. Whether the unrestricted savings can grow is still open.

## Precise assumptions

Work over $\mathbb F_3$. At each of $m$ sites the pair $(a,b)$ may take any value except $(1,2),(2,1)$. Write $x=a+b$, $y=a$, so $x=0$ implies $y=0$. Let $Q$ be a vector of quadratic polynomials on the inputs and $k$ auxiliary trits. Require $Q(0)=0$ and that every root projects to a legal input. A lift of a letter fills all other input sites with zeros and supplies the auxiliary word. Choose fixed single lifts which are roots. It suffices to do this for the four letters
$(1,0),(-1,0),(1,1),(-1,1)$ in $(x,y)$ coordinates.

Extend $E$ by zeros on the inputs. A sum of lifts is *repairable* if adding some multiple of $E$ makes it a root. Require every sum of two chosen lifts from different sites to be repairable. A triple is exceptional when at least one choice of these four letters at each of its sites has an unrepairable sum. Choosing a different representative on a correcting line has no effect on repairability. Arbitrary input-witness products, nonunique roots and $E=0$ are allowed.

[TriadLoss](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriadLoss.lean) proves the bound for any family of triples containing the exceptional ones, assuming only soundness and the stated local tests. [TriadEscape](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriadEscape.lean) instantiates it for exact projection and all six nonzero letters. [TriadBound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TriadBound.lean) gives the consequence when all triples are repairable.

## Reading the correction

Write $D(u,v)=Q(u+v)-Q(u)-Q(v)$. In the quotient of the output space by $U=\langle Q(E),Q(-E)\rangle$, write $R(u)$ for the image of $D(E,u)$. This is linear and $R(E)=0$. Write bars for the quotient map. Then

$$
\overline{Q(u+tE)}=\overline{Q(u)}+tR(u).
$$

For single roots $u,v,w$, use corrections $a,b,c$ on $uv,uw,vw$ and $t$ on the triple. Subtract the three corrected pair equations from the triple equation in the quotient to get

$$
(t-a-b)R(u)+(t-a-c)R(v)+(t-b-c)R(w)=0.
$$

This law allows two different proofs according to how many independent readings can be selected at different sites.

### Few independent readings

If all readings on a set of sites lie in a space of dimension two or less, then all cross-site polars on the selected lifts lie in an output space $H$ of dimension at most four. Indeed the pair equation gives $\overline{D(u,v)}=-a(R(u)+R(v))$ and $\dim U\le2$.

For arbitrary $r=\dim H$ the number of these sites is at most $k+4r$. To see this, project the output modulo $H$, so that cross-site polars vanish. For the four lifts $A,B,C,D'$ at one site write

$$
p=C-A,\quad t=D'-B,\quad v=-p-t,\quad s=-A-B,\quad r'=p-t,\quad w=B-A+r'.
$$

Here $v$ projects to a forbidden input and $s,r'$ are vertical. The [four-letter identity](..#application-to-ternary-quadratic-lifts) gives $Q(v)=-D(v,s)+D(r',w)$. At every site where $Q(v)$ survives the projection, choose one of the two detected vertical columns. These are independent because the corresponding rows kill every other chosen column. Thus at most $k$ such sites survive.

At the remaining $b$ sites every subset sum of the $v$ vectors has output in $H$. Only the empty subset can give zero, by soundness. Extend $r$ coordinate functionals on $H$ to the output space. Each applied to $Q$ on subset sums is a polynomial $p_j$ of degree at most two on the Boolean $b$-cube. The product $\prod_j(1-p_j^2)$ is the empty-subset indicator, of degree exactly $b$. Thus $b\le4r$. This proves `Triad.mixed`.

If no three independent readings occur at distinct sites, select a maximal independent list using distinct sites. Delete its at most two sites. The remaining readings are in its span, giving $m\le k+2+16$.

### Three independent readings

Choose three roots at distinct sites with independent readings. Assume triples meeting these sites are repairable. The triangle law implies $a=b=c$ and $t=2a$ for the three chosen roots. Expansion in the original output space now gives $Q(-aE)=0$. Indeed the triple equation equals the sum of the three corrected pair equations plus $Q(2aE)-3Q(aE)$.

Rebase to $q(u)=Q(u-aE)$ and add $aE$ to all single lifts. The origin is a root, readings are unchanged, and the three chosen roots now add in pairs without correction. Call these roots the anchors.

* **Attach one outside lift.** For any outside single $u$ choose two anchors $v,w$ whose readings are independent modulo $R(u)$. The triangle law with $c=0$ implies $a=b=t$. Put $u'=u+tE$. Then $u'+v,u'+w,u'+v+w$ are roots. Since $D(v,w)=0$, taking the rectangle difference gives $q(u')=0$ as well.
* **Close one pair.** Suppose roots $u,v,w$ have $u+w,v+w$ roots, with $R(w)$ outside the span of $R(u),R(v)$. If $u+v$ and $u+v+w$ are repairable, the triangle law with $b=c=0$ forces $t=0$. Removing $w$ then gives $q(u+v)=0$.
* **Apply closure twice.** The adjusted outside lift adds freely to its third anchor by using one of the first two as the outside reading. Otherwise all three readings would lie in a space of dimension at most two. Next any two adjusted lifts from distinct outside sites add freely using one of the three anchors. Every test used here touches an anchor.

Thus the outside sites have vanishing cross-site polars, with full soundness preserved by the vertical translation. The preceding argument with $r=0$ gives $m\le k+3$. The proof uses no bound on the original mixed rank. See `Triad.Reader.pivot`, `Triad.Reader.attach`, `Triad.Reader.close` and `Triad.star_case`.

## Counting the exceptional triples

Let $B$ be the exceptional triples. For any integer $d\ge0$, let $C$ be the sites incident to more than $d$ exceptions. Counting incidences gives $(d+1)|C|\le3|B|$.

Suppose $m>k+18+|C|+d$. Avoid $C$ and greedily choose two anchors with independent readings. Exclude up to $d$ further sites that make a bad triple with this pair, then choose a third independent anchor. At each step failure would put all remaining readings in a space of dimension at most two after deleting at most $|C|+2+d$ sites, contradicting the preceding bound.

The three anchors form a good triple. Returning to the whole set, delete one nonanchor site from each exceptional triple touching an anchor. This costs at most $3d$ sites. The independent case now gives $m\le k+3+3d$.

Set $s=m-k-18>0$ and $d=\lfloor s/3\rfloor$. The last inequality is impossible. Hence $|C|\ge s-d\ge2s/3$, giving $3|B|\ge(d+1)|C|\ge2s^2/9$.

## How close is this to sharp?

In the [six-mark construction](../correction) with $N$ blocks, a triple fails exactly when it contains a pair from opposite sides of one block, using a choice of letters marking all three sites. Indeed the crossed pair requires the shared bit to be one. A third mark in that block spoils its pattern, and a third mark elsewhere would require the bit to be zero. All choices of at most two marks work. In the version with a second mode the same analysis holds on the correcting line, since its mode and backup digits are zero there.

Within a block there are $\binom{6}{3}-2=18$ exceptional triples. For a third site elsewhere the crossed pair is unique, giving another $9\cdot6(N-1)$ per block. In total

$$
|B|=54N(N-1)+18N.
$$

The saving is $N-1$ in the first system, and $N/2-2$ with the second mode for $N=2112n$. Hence the quadratic order is attained for sound systems covering masks through a linear weight. **Sharpness for exact projection is unknown.**

For a positive control on the independent case, take $w_i=x_i^2$, $y_i(1-w_i)=0$, $(h-1)w_i=0$, $h^2=h$. This projects exactly. Set $h=1$ on singles and let $E$ change $h$. The $w$ components of the slopes from $(h-1)w_i$ give independent readings. Doubles require shift $-1$, triples require $1$ and the new origin has $h=1$.

## Checks and provenance

Run `python3 -B verify.py` here. It enumerates slope relations in dimension three, all 59,049 choices of inputs and witnesses for the three-site positive control, and every triple with every mark pattern through seven blocks for the negative control. The formula for the count on general blocks is the counting argument above. From `lean/mettapedia` run `lake env python3 -B ../../tools/witness-rigidity/replay.py TriadAudit` for the kernel replay.

The starting points are Axyss's vertical spaces and DiaRar's bound $m\le k+2r$ on the shared direction thread (items `68dbba4e3332` and `7e84919c2166`). The four-letter argument here accepts a weaker testing hypothesis at the cost of a larger constant. Our contribution is using the quotient slope, the change of origin and the incidence count to turn triple compatibility into a dimension bound. No claim of optimal constants is made.
