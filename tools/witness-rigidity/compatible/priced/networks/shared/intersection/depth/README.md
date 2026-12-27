# Two items cost two extra bits

For $k\ge 3$ players the [common-item problem](../) on two items has deterministic communication depth exactly $k+2$. A transcript is public. At each internal node a player tests any predicate of its private input and writes one bit. The answer is a property of the final transcript. Players may speak repeatedly, in arbitrary order.

With three players the ranks are 3 and 4, while 13 boxes partition the entire table. Four bits can name a box but five are necessary to agree on the answer. With four players the figures become 3, 4, 21 and six bits. More generally the logarithm of the partition number is only $O(\log k)$. Here the number of parties varies. This is a distinction between costs in the number-in-hand model and gives no separation for fixed-party log-rank conjectures.

## Why the first two messages matter

Call a player pivotal at an input if changing just its letter can change the answer. A path for that input must query every pivotal player. There is also a useful equality case.

**Tight paths.** Suppose two inputs each have the same $s$ pivotal players with a common alternative letter at each of those players. If the tree has depth at most $s$, every mixture of the two inputs gives the same answer. Indeed, both paths must query those players exactly once each. At a first divergence the common alternative takes one of the two branches. On that input the alternative goes undetected, a contradiction. Thus the paths agree and all mixtures follow the same path.

In particular, with $s\ge2$ unrestricted players and all others fixed to full sets, depth exceeds $s$. Take the two inputs where all free players hold just the first item or just the second. The empty set is a common veto, but mixing the inputs can lose both items.

**First message.** Suppose depth is at most $k+1$, so each child has depth at most $k$. If neither singleton shares the full letter's reply, both singletons have the same reply. Consider the child taken by the empty letter. If that reply is also the full letter's, keep the speaker full on both inputs. Otherwise give the speaker the two respective singletons. Give every other player the two respective singletons. All $k$ players can now veto in this branch and two distinct players other than the speaker can spoil a mixture. This contradicts the tight-path lemma.

We may therefore restrict the first speaker $p$ to the two letters containing item $a$. Write $b$ for the other item.

**Second message.** If the speaker is $p$ again, fix $p$ to full. The $k-1$ remaining players require more than $k-1$ bits. Otherwise call the speaker $q$. If some letter containing $b$ gives the same reply as the singleton $a$, use that letter for $q$, full for $p$ and just $b$ for everyone else. All $k$ players are pivotal in this child. Either speaker can switch to just $a$ and any third player can use the empty set.

In the remaining case take the branch allowing both letters containing $b$ at $q$. The public promises are now that $p$ holds $a$ and $q$ holds $b$.

**Opposite promises.** With $s$ players including these two, those promises still require $s$ bits. With only the pair left, opposite singletons give a no input at which either player can change the answer. Otherwise, when an ordinary player speaks, fix that player to full and induct. When a promised player speaks, fix that player to full. All remaining players can be pivotal together. Give the other promised player the full set and the ordinary players only the item outside the remaining promise. The promised player can withdraw that item and any ordinary player can veto. This also handles repeated queries to players whose letters were already fixed, since they give a fixed response. So after the first two messages there must be room for at least $k$ more.

## Attainment and checks

Ask each player whether both items are present until the first nonfull input. At most two more bits reveal whether it is empty or which singleton it holds. If a singleton survives, every remaining player reports only whether it has that item. If everyone is full the answer is yes.

The [independent check](../../depth.py) tries every nontrivial local split, up to swapping replies and permuting players. For one through six players it gives depths 1, 3, 5, 6, 7 and 8. The construction above uses three and four bits for the first two sizes and is optimal thereafter.

The [Lean modules](../../../../../../../../lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity) use the prefix `PublicBits`.

| Modules | Results |
|---|---|
| Tree, Veto | `sensitivity`, `tight`, `veto_bound` |
| Vote, Cross, Mixed | `vote`, `promised`, `one_promise` |
| Lower, Upper | `leftover`, `lower`, `protocol`, `exact_depth` |

For background on this communication model see [number-in-hand partition arguments](https://arxiv.org/abs/0909.5684) and the [OpenGoat small tables](https://opengoat.com/c/pnp/t/b4106fdccbcf2e12384569fde7c39d07690cb8d0bf6d5e9f1a7a09a10ea9feb4). The tight-path argument uses the order of the messages in addition to the existence of a partition.

Run from the Lean project directory.

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.PublicBitsUpper
lake env python3 -B ../../tools/witness-rigidity/replay.py PublicBitsAudit
python3 -B ../../tools/witness-rigidity/compatible/priced/networks/shared/depth.py
```
