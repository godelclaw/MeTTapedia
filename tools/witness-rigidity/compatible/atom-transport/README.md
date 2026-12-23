# Stability and the cost of repeating an observation

Consider the [three readings on $6(n+1)$ states](../layer-transport). Let $P$ be the extra disagreement from having to choose a single pairing before the reading is announced. Put $\varepsilon=2-P$. Write $u_b$ for the population with mass $2^l/[3(2^{n+1}-1)]$ at each slot of layer $l$ on side $b$.

## Stability for arbitrary probability laws

For some orientation $b$, the two actual populations satisfy

$$
\operatorname{TV}(p,u_b)+\operatorname{TV}(q,u_{1-b})\le12\varepsilon.
$$

The constant is independent of the number of layers. Consequently, for any $k\le n$ with $72\cdot 2^k\varepsilon\le1$, **both** populations need at least $3(k+1)$ distinct states. Conversely, for $k<n$, populations on just $3(k+1)$ states each attain loss $1/(6\cdot2^k-3)$ by retaining the top $k+1$ layers. At $k=n$ the loss is zero. This pins down the number of required layers to within an additive constant.

## Equal weights and repeated states

Allow any common list length $m>0$ but cap the number of occurrences of each state in either list at $L$.

* Zero loss is possible exactly for $L\ge 2^n$.
* For $L<2^n$ every pair has loss at least $1/(6L+6)$. This gives a fixed gap of at least $1/12$ for two equal-sized uniform subsets when $n>0$.
* For $L=2^k<2^n$ the same truncation gives loss $1/(6L-3)$. In particular the leading constant $1/6$ in the lower bound is sharp along these caps.

Here a list represents a probability law by its empirical frequencies. These bounds concern the representation of a witness. They make no assumption about independent sampling.

## Proof

Let $D_i$ denote the individual optimal mismatch of reading $i$. Reusing the plan for any one reading gives $D_i+D_j\le\varepsilon$ for any distinct $i,j$, so $\sum D_i\le3\varepsilon/2$. Coupling the common mass on the diagonal gives $\|p-q\|_1\ge P$.

For a signed difference array let $C_l$ sum the two absolute entries in slot two of layer $l$. Let $R_l$ sum absolute cell discrepancies on that layer for the first two readings, and $V_l$ for the links to the next layer in the third reading. The six-cycle bounds the absolute mass of layer $l$ by $3C_l+R_l$. The three-state cells give $2C_l\le C_{l+1}+R_l+V_l$. Summing yields

$$
\|p-q\|_1\le 6 C_n - 3 R_n + 4\sum_l R_l +3\sum_l V_l.
$$

Subtract a nonnegative multiple of an oriented exact difference $u_b-u_{1-b}$ to cancel one top slot. Cell discrepancies stay unchanged, and the two paths around the cycle now give $2C_n\le R_n$ for the residual. Each reading's total absolute discrepancy is at most twice its individual price. Thus the residual has norm at most $8(D_1+D_2)+6D_3\le11\varepsilon$. Splitting into the two disjoint target sides costs at most twice the common mass, bounded by $\varepsilon$. Renormalizing adds at most the same error again. This proves the total variation bound.

For the repetition bound one can avoid renormalization. The layer estimate directly forces one of the top slot-two probabilities to be at least $1/6-\varepsilon$. Below the exact cap the [integer gap](../layer-transport) gives $1/m\le\varepsilon$, while each probability is at most $L/m$. Hence $(6L+6)\varepsilon\ge1$.

## Checks

The [independent integer check](checks.py) cancels common states and uses bipartite flow for the remaining agreements. Cancellation is optimal by the triangle inequality for the sum of the three disagreement prices. It tests 231 geometric examples, 1,000 perturbations and 1,000 random pairs.

See the [Lean audit](../../AtomTransportAudit.lean) and [AtomTransport modules](../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity). Key statements include `stability`, `required`, `sufficient`, `peak`, `cap_full`, `cap_loss`, `dyadic` and `uniform_loss`. From the Lean project run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.AtomTransportSupport
lake env python3 -B ../../tools/witness-rigidity/replay.py AtomTransportAudit
python3 -B ../../tools/witness-rigidity/compatible/atom-transport/checks.py
```
