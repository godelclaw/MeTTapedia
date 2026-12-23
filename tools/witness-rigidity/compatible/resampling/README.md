# Which changes can a reading hide?

Two inputs give the same reading. Apply the same translation to both. How much does a message have to tell us to predict the **difference** of the new readings?

* Even the full collection of partitions inside the polar kernels, taken up to relabeling separately in each kernel, can miss an exponential factor. Two regular quadratic observers on four trits require **7 versus 3** messages. They have identical second differences. On $n$ copies the exact prices are $7^n$ and $3^n$.
* A small image imposes a constraint on the hidden changes. Sample two inputs with the same reading by the rule below. Near the [general lower bound](../kernels), their difference must admit more contexts on a logarithmic average than either input does. We get a new necessary rank condition for the [ternary separation question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2).

## Exact cost with a common update

Let $q$ be the order of a finite field of odd characteristic. Write $p=(x,t,z)$. Compare

$$
B(p)=((1+t)x,t,z+x^2),\qquad L(p)=((1+x)t,x,z+x^2).
$$

For either $f=B,L$, add a fourth input $s$ and report

$$
F(p,s)=(f(p),s,s p).
$$

The hidden inputs $u,v$ satisfy $F(u)=F(v)$. The requested answer for an update $a$ is $F(u+a)-F(v+a)$. In the [first model](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisplacementMessage.lean) one message chosen from the pair must work for every subsequent $a$. The decoder sees only the message and $a$. In the second model both parties can use $a$ and the common initial reading before choosing the message.

**The [exact costs](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisplacementPrices.lean) in both models** are $q(q-1)+1$ for $B$ and $q$ for $L$. Here cost counts possible messages. In bits the cost of indexing $r$ messages is $\lceil\log_2 r\rceil$.

The proof is short. For $s\ne0$ the reading determines the input. At $s=0$ every nontrivial fibre of $B$ has $t=-1$ and $z=c-x^2$. Two members can differ by $(b,0,d)$ with any $b\ne0$ and any $d$, or by zero. Indeed $x-y=b$ and $y^2-x^2=d$ determine $x+y=-d/b$. For $L$ the nontrivial fibres are lines with $x=-1$ and fixed $z$. Their differences are $(0,b,0)$. Each list already occurs in a single fibre. The update adding one to $s$ exposes the difference in the last output. This proves necessity even with advance information.

For sufficiency, any quadratic has a biadditive second difference $H(u,v)=F(u+v)-F(u)-F(v)+F(0)$. On a pair with equal readings the future response is $H(u-v,a)$. Sending the difference therefore works. The [product law](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisplacementProduct.lean) repeats the witnessing fibre and translation, so even a joint code has to pay the product of the prices.

### Why the ordinary statistics agree

The two maps share $H$, and $w\mapsto H(w,-)$ is injective. The [odd parts](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisplacementRegular.lean) are also injective. In particular every kernel $K_v=\{u:H(v,u)=0\}$ is literally the same for the two maps. At each $v$, their restrictions to $K_v$ have [isomorphic partitions](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisplacementComparison.lean).

To see this, write $v=(p_0,s_0)$. If $s_0\ne0$, then $s_0 p+s p_0=0$ determines $p$ from the reported $s$. If $s_0=0$ and one of the first two coordinates of $p_0$ is nonzero, the two polar equations force $x=0$. Both observers are injective there. Otherwise, at $s=0$, the involution

$$
(x,t,z)\mapsto(t,x,z+x^2-t^2)
$$

carries the partition of $L$ to that of $B$. Use the identity at $s\ne0$. Taking $v=0$ includes the global partition. This argument also works independently in every component of a product. The relabeling inside a kernel need not commute with the translations. That distinction has a measurable price.

## A constraint on small quadratic images

Let $S$ be a finite subgroup of an abelian group, $D=|S|$, and $f$ a quadratic observation into an abelian group with biadditive second difference $H$ and injective odd part $x\mapsto f(x)-f(-x)$. Write $N=|f(S)|$. All kernels below are restricted to $S$. Use the following sampling rule.

1. Choose $(x,y)$ uniformly from the ordered pairs satisfying $H(x,y)=0$.
2. Keep the context $x$ and the reading $f(y)$. Choose $z$ uniformly in $K_x$ with $f(z)=f(y)$, allowing $z=y$.
3. Put $w=y-z$. This is a change hidden by the reading. Both $(x,y)$ and $(x,z)$ have the original uniform law.

Put $k_y=|K_y|$. This counts contexts compatible with $y$. For $D>1$ and $N\le D^{0.5858}$, the Lean results imply all three statements below.

* The [mean of $\log k_w$](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResamplingBounds.lean) exceeds the mean of $\log k_y$ by at least $0.023\log D$.
* With [probability at least $1/41$](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResamplingDirections.lean), $k_w>D^{3/5}$. There are at least $D^2/(41N^3)$ distinct collision differences with such a kernel, counting zero.
* Even knowing $x$, a [code for $w$](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResamplingMessage.lean) needs expected length at least $0.467\log D$ in natural units. The code only needs to obey the Kraft inequality on possible differences for that context. When $w\mapsto H(w,-)$ is injective on $S$, the [same bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/DisplacementCost.lean) holds for a message that predicts every future signed response, even if the encoder can use the entire pair. Here the decoder gets the context and the translation. No initial reading is supplied to that decoder.

For the OpenGoat problem, a sign centre has nonzero sum in each pair of trits. The independent directions from findings `409cac8ba66d` and `1ea5e5e194d3` give a legal flat with $D=3^m$ and injective odd part after translating the origin to the centre. If the **whole legal image** has size $N\le 3^{0.5858m}$ and $m>0$, then at every sign centre there is [such a flat](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResamplingTernary.lean) with at least

$$
\frac{3^{2m}}{41N^3}
$$

collision differences $w$ at which $H(w,-)$ on that flat has rank **strictly below $2m/5$**. In particular this forces a nonzero such direction for $m\ge14$. Rank here refers to the linear map from displacements on the flat to the original output space.

The threshold $0.5858$ is only slightly above the unconditional exponent $2-\sqrt2=0.585786\ldots$. The sharp question asks for $\log_3 2=0.630929\ldots$. We have no example in the small-image regime and no proof that it is empty. The result gives a test for that regime and does not resolve the general bound or P versus NP.

## Where the variation comes from

Here is a derivation of the inequalities used in the proof. Let $R=\log\sum_x k_x$, $U=\mathbb E\log k_x$, $T=\mathbb E\log |f(K_x)|$ and $\ell$ be the expected log size of the class of $y$ in $K_x$. The joint entropy of $(x,y,z)$ is $R+\ell$, and that of $(y,z)$ given $x$ is $U+\ell$. Sending $f(y)$ then a class index gives $\ell\ge U-T$.

Write $C=\mathbb E\log |K_y\cap K_z|$ and $J=\mathbb E\log k_w$. The entropy of $y$ is $R-U$. Its two opposite readings determine it and have the same distribution, so the entropy of $f(y)$ is at least $(R-U)/2$. The states $y,z$ have identical marginals and share this reading, so their joint entropy is at most $3(R-U)/2$. Given the pair, $x$ lies in their common kernel. Thus $R+\ell\le 3(R-U)/2+C$, which gives

$$
5U-R-2T\le 2C.
$$

The second estimate uses the actual difference. Inside $K_x$ the possibilities for $y$ at fixed $w$ lie in a translate of $V=K_x\cap K_w$. Let $a=\mathbb E\log |V|$, $b=\mathbb E\log|f(V)|$, and $\beta=0.585786$. For any subgroup $W$, write $M(W)$ for the number of ordered orthogonal pairs inside it. The [kernel packing theorem](../kernels) gives

$$
\sum_{w\in W}|f(W\cap K_w)|\le |f(W)|^2,\qquad
\log M(W)\le 2\log |f(W)|+\beta(1-\beta)\log|W|.
$$

For the second inequality use the uniform subgroup growth exponent $\beta$ supplied by the same theorem. The first inequality licenses a description of $w$ given $x$ with mean cost $2T-b$. Describing $y$ inside its translate then gives $U+\ell\le2T-b+a$.

A different description of $y$ charges less when $K_y\cap K_w=K_y\cap K_z$ is large. For every translate $v+V$,

$$
\sum_{y\in v+V}|K_y\cap K_w|\le \frac{k_w}{|V|}M(V).
$$

Indeed $|K_y\cap K_w|/k_w\le |K_y\cap V|/|V|$. For each $u\in V$ there are at most $|K_u\cap V|$ members of the translate orthogonal to $u$. This proves the [translated sum bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResamplingTranslate.lean). Give each possible $y$ weight proportional to the size of its common kernel, dividing by the displayed upper bound. Using $M(V)$ and adding the cost for $w$ yields

$$
U+\ell\le 2T+b+J-C-(1-\beta(1-\beta))a.
$$

To constrain $a$, subtract a representative of the translate from $y$ to obtain $v'\in V$. Then $(w,v')$ is an orthogonal pair in $K_x$ which determines $(y,z)$ given $x$. Define $a',b'$ as for $a,b$ with $v'$ in place of $w$. Either endpoint can go first. Using packing once for each endpoint and the subgroup lower bound inside their intersection yields

$$
U+\ell\le2T+b-\beta(a+a'-U).
$$

The same bound with $b'$ holds, as does $U+\ell\le 2T-b'+a'$, and $b'\ge\beta a'$. These are the [local inequalities](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResamplingConstraints.lean).

Eliminate the auxiliary averages together with the [outer inequalities](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResamplingBounds.lean) $2\log D\le\log N+R$, $T-U\le 2\log N-R$ and $\beta(2U-\log D)\le2T-U$. For $\delta=\log N-\beta\log D$, the resulting bounds include

$$
J\ge 0.615\log D-371\delta,\qquad
J-U\ge 0.029\log D-406\delta.
$$

The local inequalities also give $U+\ell-a\ge0.467\log D$ in the small-image regime. This is a lower bound for describing $w$ given $x$, since specifying $y$ afterwards costs at most $a$ on average. Finally each fixed $w$ has probability at most $N^2/\exp R$. For fixed $x,y$ only one $z$ is possible at this difference. Summing its conditional probability over a whole class cancels the class size. Summing over contexts leaves the [packing bound](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ResamplingTail.lean).

## Background and verification

The cost comparison is a special case of [zero-error coding for computing](https://www.mdpi.com/1099-4300/26/4/338). The parabola uses the classical [finite-field Sidon property](https://arxiv.org/abs/1003.3576). The [Kraft bound and entropy inequality](https://web.stanford.edu/class/ee376a/files/2017-18/lecture_6.pdf) are standard. The Lean proof uses real code lengths directly. The constructions here combine a common quadratic part with a translation exposing the signed change, and use resampling and translated kernel counts to constrain compression. No historical priority claim is intended.

The [resampling audit](../../ResamplingAudit.lean) and [translation audit](../../DisplacementAudit.lean) list the statements. From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py ResamplingAudit DisplacementAudit
```

Run `python3 -B tools/witness-rigidity/compatible/resampling/checks.py` from the repository root. The [independent checks](checks.py) cover all 729 normalized quadratic maps on the ternary plane and two three-trit examples before the fourth coordinate is added. They verify the common polar form and the partition comparison in every context of the four-variable examples over the fields of order three and five. There are 2,916 and 125,000 update checks respectively on distinct inputs with equal readings. The small finite tests check intermediate inequalities and the exact message prices. They do not supply a small-image example.
