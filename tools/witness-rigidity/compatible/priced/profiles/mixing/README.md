# Counting three-colourings from local inequalities

Consider a finite simple graph $G$ with $N$ vertices and $m$ edges. Fix an integer $k\ge0$. Require that no path without immediate reversals returns to its starting point in $1$ to $2k+1$ steps. Assign a real weight $q_{uv}\in[1,B]$ to each directed edge $u\to v$ and choose $0\le\gamma<1$. Write

$$
C(u,v)=N(v)\setminus\{u\},\qquad S(u,v)=\sum_{w\in C(u,v)}q_{vw}.
$$

At every directed edge require at least one of the following inequalities.

1. $S(u,v)\le \gamma q_{uv}$.
2. $C(u,v)=\{w\}$ and $S(v,w)\le 3\gamma q_{uv}$.

Set $\epsilon=B\gamma^k$. For the number $Z$ of proper three-colourings we have

$$
3^N\bigl(\tfrac23(1-2\epsilon)\bigr)^m
\ \le Z\le\
3^N\bigl(\tfrac23(1+2\epsilon)\bigr)^m.
$$

The lower bound assumes $2\epsilon\le1$. The upper bound works for every $\epsilon$ above. The same inequalities hold after arbitrary edge deletions, using the remaining edge count. Thus for sequences with bounded edge density, growing girth and common $B,\gamma$, the error in $\log Z$ relative to $N\log 3+m\log(2/3)$ is $o(N)$. This is an upper bound on the number of columns needed in the [compatibility rank construction](..).

[TreeBias.Contract.count](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TreeBiasCount.lean) and [count_lower](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TreeBiasLower.lean) prove the finite estimates. The finite proof even permits $\gamma\ge1$. The asymptotic reading requires $\gamma<1$.

## What propagates

Delete an edge $uv$ and hold $u$ fixed. At $v$ let $W_i$ count colourings with colour $i$, and $M_i$ those avoiding $i$. Use the three labelled colours throughout. Write $T=\sum W_i$. Then $M_i=T-W_i$. The sum of the $M_i$ is $2T$.

A nonnegative vector $x$ has bias at most $b$ if $x_i-x_j\le b(x_i+x_j)$ for every ordered pair. This includes the all-zero vector. It gives the following local rules.

* A comparison from $a$ to $b$ with error $e$ followed by one from $b$ to $c$ with error $f$ costs at most $e+f$, for nonnegative parameters. For $a>c$ and $f<1$, cross multiplication gives $(1+ef)(a-c)\le(e+f)(a+c)$. The other cases are automatic. [The finite sum rule](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourBiasTelescope.lean) allows an arbitrary nonnegative function of the changed coordinates.
* Passing from $W$ to $M$ does not increase bias. For distinct colours the absolute difference is unchanged and $M_i+M_j\ge W_i+W_j$.
* Passing twice gives $T+W_i$ up to common scaling. Now the denominator $2T+W_i+W_j$ is at least $3(W_i+W_j)$. This proves [contraction by one third](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourBiasAvoid.lean). It is exact for $W=(1,0,0)$.

### At a branch

To compare $W_i$ with $W_j$, remove the incident edges at $v$ and forbid colour $i$ at all remaining neighbours. Change these prohibitions to $j$ one neighbour at a time. At each change, one compares $M_i$ and $M_j$ at the affected neighbour under the same exterior conditions. Restrictions on the other neighbours stay in force. The [root comparison](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/ColourBiasRoot.lean) adds these costs. No factorization of the joint distribution of the neighbours is assumed.

### Keeping the exterior outside

For an incoming edge $u\to v$, look at $v$ and the endpoints of paths of at most $2k$ more steps starting there, excluding immediate returns. Permit any common exterior predicate invariant under recolouring each site in this region. Take any subgraph with $uv$ absent. The [decay bound](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TreeBiasDecay.lean) for the bias of $M$ at $v$ is $\gamma^k q_{uv}$.

At depth zero bias is at most one. For the induction, changes at the other neighbours of $v$ are [outside the next region](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TreeBiasCone.lean). A violation would give a short closed walk without immediate return. Using the first inequality sums the next biases over one step. With a single forward neighbour, the second inequality uses the two-step rule and sums over the next two steps. If the sole forward edge has also been deleted the bias vanishes.

### Restoring the edges

Fix the colour of $u$. This restriction is exterior by the girth condition. The proportion of old colourings that survive insertion of $uv$ is controlled by one component of $M$. Summing the pairwise inequalities against the other two colours gives

$$
\tfrac23(1-2\epsilon)T\le M_i\le \tfrac23(1+2\epsilon)T.
$$

These inequalities are valid even when $T=0$. Sum over the colour of $u$, then [insert one edge at a time](../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity/TreeBiasEdge.lean), starting with $3^N$ unrestricted assignments.

## Comparison and checks

[Bandyopadhyay and Gamarnik](https://arxiv.org/abs/math/0510471) use decay of correlations to count colourings on graphs of large girth. Their colouring argument with at least one more colour than the degree bound does not by itself cover three colours and maximum degree three. [Gamarnik, Katz and Misra](https://arxiv.org/pdf/1207.1223#page=7) use successive changes of neighbour restrictions in list colouring. The criterion here combines a count comparison that tolerates empty families with a choice between one and two steps at each directed edge. It allows arbitrary dependence in the common exterior. It makes no claim of strong spatial mixing under perturbations at arbitrarily close sites.

The [independent tests](bias.py) check 729 local vectors, all 512 possible joint relations between two children and 1,260 cycle cases including 126 impossible boundaries. On cycles of length three through eight, remove one edge, try every subset of the remaining edges and fix all colours outside the allowed region in every way. Unit weights with $\gamma=1/3$ suffice. Ignoring girth gives a false bound already on a triangle. Pin one end of the deleted edge to zero. At the other end $W=(2,1,1)$, so $M$ has bias $1/5$, exceeding the $1/9$ that two unjustified steps of contraction would predict.

## Verification

Run from the Lean project directory. The [comparison audit](../../../../ColourBiasAudit.lean) lists 37 results and the [graph audit](../../../../TreeBiasAudit.lean) lists 28.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.TreeBiasLower
lake env python3 -B ../../tools/witness-rigidity/replay.py ColourBiasAudit TreeBiasAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/profiles/mixing/bias.py
```
