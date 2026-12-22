# When mixed vertical terms are absent

For the [OpenGoat quadratic image question](https://opengoat.com/c/pnp/t/504d4db14d4f3e3b9124c840b586deb91dd7569ff83447469f3768150f9851d2), write each input pair as $(x,y)$ where $x$ is the sum of the two original entries and $y$ is the first entry. The forbidden letters have $x=0,\ y\ne0$. Let $P$ be any ternary quadratic map that separates the legal words from the others. Let $m$ be the number of sites.

**If $P$ has at most $m$ output trits and no $y_i y_j$ terms for distinct sites, the legal words have at least $2^m$ different outputs.** Terms $x_i x_j$, $x_i y_j$ and arbitrary single-site quadratics are allowed in the hypothesis. In fact every mixed term must then vanish. Independent marks $y_i^2-x_i^2$ attain the bound.

More generally, the output dimension can be arbitrary if the Jacobian has rank at most $m$ at every centre with all $x_i\ne0$. Call these the sign centres. By the independent selection argument of OpenGoat contribution `409cac8ba66d` this rank is at least $m$ there.

## A local result

Write $P(c)=b+Lc+B(c,c)$ with polar form $H(u,v)=B(u,v)+B(v,u)$ and derivative $J_c=L+H(c,-)$. At a sign centre $c$, let $u_i$ equal its letter at site $i$ and zero elsewhere. Let $v_i$ be the unit step in $y_i$, which is $(1,-1)$ in the original coordinates. Write
$$
A_i=J_c u_i,\quad D_i=J_c v_i,\quad R_{ik}=H(u_i,v_k).
$$
Call two sites linked when their nonzero $D$ columns are proportional. Call a site isolated when $H(v_i,v_k)=0$ for every $k\ne i$.

**At minimum rank throughout, every link touches a nonisolated site.** This includes links that switch partners as the input changes. Thus a counterexample to the image bound must have excess rank somewhere or exhibit a link and an incident mixed vertical term at one sign centre.

The [matching theorem](../quadratic) determines the derivative at a single centre. A link has $A_i=A_j\ne0$, and no third site can be linked to either one. Whenever $A_i,D_i$ are both nonzero, site $i$ has a partner. Also, if $D_i=0$, then $A_i$ cannot be a multiple of any $D_j$ with $j\ne i$. Indeed, otherwise a kernel vector could use both directions at $i$ and only the vertical direction at $j$, contradicting the reflection test. See `Test.pattern`.

### Step 1. An isolated endpoint loses its square

Suppose $i,j$ are linked and $i$ is isolated. Vary $c$ by $t v_i$. All $D_k$ except $D_i$ stay fixed. We have
$$
D_i(t)=D_i+tH(v_i,v_i),\qquad
A_k(t)=A_k+tR_{ki}+[k=i]\,tD_i(t).
$$
Whenever $A_j(t)\ne0$, site $j$ must still be linked to $i$, since all the other potential partners have unchanged vertical columns. As $A_j$ is affine in $t$ and nonzero at zero, choose $t\ne0$ with $A_j(t)\ne0$. Then $D_i(t)=\pm D_i$.

The positive sign gives $H(v_i,v_i)=0$. The negative sign would give $D_i(-t)=0$ and $A_j(-t)=0$. From $A_i(t)=A_j(t)$ we get $R_{ii}-R_{ji}=D_i$. Hence $A_i(-t)=-tD_i$ is a multiple of $D_j$, impossible. Thus $H(v_i,v_k)=0$ for **all** $k$. See `Test.no_square`.

### Step 2. Compare two flips

Suppose now that both endpoints are isolated. After any shift by $v_k$ their vertical columns stay linked. Equality of the radial columns before and after the shift gives
$$
R_{ik}+[i=k]D_i=R_{jk}+[j=k]D_j.
$$

Flipping site $i$ means replacing $c$ by $c+u_i$, still a sign centre because $2=-1$. Denote quantities there by superscript $i$. We have
$$
D_k^i=D_k+R_{ik},\qquad
D_i^i=R_{ji}=:T,\qquad D_k^i=D_k^j\quad(k\ne i,j).
$$
We claim $T$ is a multiple of $D_i$.

If $T\ne0$, shift by $v_i$ at the flipped centre. Every vertical column is fixed and $A_i^i$ changes by $-R_{ii}+T=D_i\ne0$. Consequently $i$ has a partner $k$ at that centre. Indeed the radial column is nonzero at one end of the shift, and the link it forces holds at both ends. The partner's radial column changes by the same amount, giving $R_{ki}=D_i$. If $k=j$ the claim follows.

Otherwise move to the centre with $j$ flipped instead. The column $D_k^j=D_k^i$ is still nonzero and the change in $A_k^j$ under the same shift is still $D_i$. Its partner must be $i$ or $j$. A third outside site would have the same vertical column at both centres, so $k$ would have two partners at the first one. At the second centre the changes for $i$ and $j$ are respectively
$$
R_{ii}+D_i^j=(T-D_i)+(D_i+T)=-T,\qquad -R_{ji}=-T.
$$
Hence $D_i=-T$, proving the claim. See `Test.respond`, `Test.switch` and `Test.restrict`.

### Step 3. Force an actual forbidden change

Apply the claim in both orders. All four $R$ entries on the pair belong to the same line spanned by $D_i$. Write $D_j=tD_i$, $t\ne0$, and put $v=t v_i-v_j$. We have $J_c v=0$ and $B(v,v)=0$. The two vectors $H(u_i,v)$ and $H(u_j,v)$ lie on one line. Choose a nontrivial dependence with coefficients $a,b$ and scale so that $a=-1$ or $b=-1$.

The word $z=c+a u_i+b u_j$ is legal and has a zero letter in the pair. The word $z+v$ is illegal. Yet $J_z v=0$, so $P(z+v)=P(z)$. This contradicts separation and proves `Test.no_link`.

When there are no mixed vertical terms there are no links. The [earlier one-letter argument](../quadratic) now eliminates all the other mixed terms. Independent derivative columns give an injective cube of legal words. This last step is where the numerical bound enters.

## Controls

A reflection check at every sign centre does not imply separation. On two sites $(x,y),(u,v)$ consider
$$
P=(x^2+u^2,\ xv+uy).
$$
The radial columns are both $(-1,xv+uy)$ and the vertical columns are $(0,u),(0,x)$ at sign centres. The local matching rule holds everywhere it is required. But every input with $x=u=0$ maps to zero. This includes the origin and eight forbidden words. Step 3 uses such a change away from sign centres.

Conversely, appending $xu$ to the independent marks retains separation without a mixed vertical term. The derivative can now have rank three, and the extra term survives. This illustrates the role of the rank hypothesis in the rigidity statement.

The [independent calculation](checks.py) fixes the first sign centre at $((1,0),(1,0))$ and normalizes a linked pair to the two coordinate vectors. Up to output translation, $3^{18}=387{,}420{,}489$ two-output coefficient pairs remain with no mixed vertical term. Necessary scalar conditions leave 2,296 pairs. Six pass the complete matching test. All six pass every direct sign-centre reflection check, and all six have a collision at zero sums. The three example maps in the script have respectively five, four and eleven legal values. The general theorem uses no enumeration of quadratic maps.

## Reproduction

The [Lean audit](../../TurnAudit.lean) lists the results. `Turn.Test.rigidity` proves the equivalence of the two vanishing conditions under the rank and separation hypotheses. `Turn.Test.sharp` covers arbitrary output spaces, `Turn.ternary` gives the coordinate version, and `Turn.obstruction` describes the remaining cases. The unrestricted [group bound](../kernels) still applies in those cases.

From `lean/mettapedia` run

```sh
lake env python3 -B ../../tools/witness-rigidity/replay.py TurnAudit
```

From this directory run

```sh
python3 -B checks.py
python3 -B ../kernels/export.py turn > Turn.lean
```

The calculation uses NumPy. The Mathlib-only export also passed Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
