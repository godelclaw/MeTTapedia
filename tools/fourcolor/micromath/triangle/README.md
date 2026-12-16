# A boundary triangle transports repair

A repair theorem says something about **every** permitted exterior.
A colouring that works in one exterior may be useless in another.
Even within one exterior, the final boundary colours can differ from
the initial ones.

The Micromath theorem `diagram-triangle-guard` transfers a repair
between **marked** disks. If the larger disk has no bad contracted
colouring in its chosen palette order, the smaller disk has none in
its own order. The proof carries the entire exterior family through
the change of boundary. It works for all graph sizes.

## Geometric input

Take graphs H and K and the two ordered rings

```text
H     x -------- y --- r --- back to x
K     h(x) -- z -- h(y) --- v --- back to h(x)
```

Here r and v are lists of equal length. The following conditions suffice.

* H is simple. The naming function h takes H vertices to K vertices.
* For every H edge, both ends belong to H and the edge maps to a K
  edge, with the possible exception of xy in either order.
* x, y and every entry of r belong to H. Each entry of v is the image
  under h of the corresponding entry of r.

There is no bound on either graph. No choice of colours occurs in
these hypotheses. In a triangle subdivision the new vertex z is also
joined to the third corner w. This matters when **lifting an input**.
The restriction of an already successful colouring needs fewer facts.

In the exported formula X is `((H,K),((x,y),(z,(h,(r,v)))))` and Y is
`((a,b),t)`. Write + for XOR. For distinct nonzero differences a,b and
a valid old trace, the conclusion is the implication

```text
good(K, h(x)::z::h(y)::v, a::b::t)
   => good(H, x::y::r, (a+b)::t).
```

Here good means membership in the trace space and a proper extension
somewhere in every Kempe-closed family containing that trace. Such a
family is closed under palette permutations and supplies a noncrossing
matching for each word and direction, valid for every permitted switch.

## Proof by hand

1. Start with any such family P on the old ring. Form Q from **all**
   splits of members of P with two distinct nonzero initial differences.
   A trace is realised by a cyclic vertex word. If its first vertex
   has colour X, insert X+a after X. The old next colour is X+a+b.
   Thus the new differences are a and b. The rest of the path still
   ends at X, so this also proves the length and wraparound claims.
2. A permutation p of four colours acts on differences by
   F(d) = p(0)+p(d). It permutes the three nonzero differences and
   preserves addition since the sum of any two different nonzero
   elements is the third. Consequently Q is palette closed. Both
   words have exactly the same transformed suffix.
3. For each member of Q, open its decomposition and choose the matching
   supplied by P in the requested direction. In direction a+b insert
   an adjacent matched pair. In directions a and b the one active new
   position inherits the old partner. This choice precedes the switch.
   The new adjacent pair switches together, or the single active letter
   switches with its inherited partner. In each case merging commutes
   with the switch. Hence Q is Kempe closed.
4. Apply the larger goodness theorem once to Q. It returns a possibly
   different trace p::q::u in Q and one proper K colouring k. Its pullback
   on H is the function i ↦ k(h(i)). Each inherited edge is proper.
   The remaining edge xy is proper because p and q differ. Its difference
   is p+q. The rest of the trace is exactly u by the list alignment.
   Thus the entire colouring returned downstairs hits the original P.

The condition p ≠ q is essential. For example the path coloured
0,1,0 has two equal nonzero differences. Merging them would give zero
on xy. Knowing only that each of the two differences can be nonzero
loses precisely this constraint.

## How to lift a contracted input

A mark on an edge asks that its ends have equal colours. All unmarked
edges ask that their ends differ. These constraints apply to inputs.
A successful output must be proper on **every** edge.

To lift an input, also require a left inverse of h on H vertices.
The image misses z, which belongs to K. The old chord xy exists
and is unmarked. Fix a third vertex w of H. Every K edge has
endpoints in K. Away from z it pulls back under the inverse to an
H edge with exactly the same mark status. Every edge at z is
unmarked and its other end is among h(x), h(y), h(w).

Copy the original assignment along the inverse. Give z any colour
missing at x, y, w. This defines a single assignment even when
some of those colours agree. The new differences a and b are nonzero.
They differ because x and y differed. Their sum recovers the old
difference and the rest of the ordered trace is unchanged.
`diagram-triangle-contract` uses that assignment to call the larger
repair once, then applies the four steps above.

Two further changes of representation are needed.

* **Palette order.** On a valid disk, `diagram-guard-repair` equates
  absence of `encodingColorCandidates` with positive repair for every
  contracted assignment having a valid trace. A bad input could be
  normalized in the chosen order by the stock normalization theorem.
  Conversely a normalized bad candidate would itself violate repair.
* **Cyclic origin.** Rotate an entire closed family and use the same
  permutation on every position. Relabelling commutes with rotation.
  Transport the matching, then every permitted switch. The successful
  colouring on the rotated disk is already a colouring on the same
  graph. Inverting the rotation recovers its original trace.
  `diagram-turn-by` iterates this argument by natural induction.

In `diagram-triangle-guard` the X chart is unchanged. The Y argument is
`(((oldData,oldOrder),(newData,newOrder)),((i,j),(inverse,w)))`.
Each data record uses the stock structural, naming, layout, code and
contract fields. The two valid codes must decode to H and K. Rotate
the stored H ring left by i to obtain the chart ring, and rotate the
chart K ring left by j to obtain the stored K ring. With this geometry
and the decoded marks, the only repair premise is absence of bad
candidates for K. The conclusion excludes bad candidates for H.

## Scope of verification

These are seventeen fresh builds from the finitary axioms in
[Mirek Olšák's Micromath](https://git.olsak.net/mirek/Micromath/src/commit/a0be60c64bb4f63d30dc090b81d2820c3cb2d764).
Each count includes its prerequisites. They overlap.

| Statement | Instructions |
|---|---:|
| trace-source-word | 31,372 |
| trace-split-size | 307,462 |
| trace-split-palette | 365,760 |
| diagram-split-projection | 820,036 |
| diagram-triangle-restriction | 308,536 |
| diagram-triangle-repair | 872,937 |
| color-avoid-three | 62,466 |
| diagram-triangle-lift | 361,653 |
| diagram-triangle-contract | 947,148 |
| trace-turn-type | 498,951 |
| trace-turn-palette | 508,796 |
| trace-turn-closed | 693,022 |
| diagram-turn-good | 724,277 |
| diagram-turn-contract | 728,484 |
| diagram-turn-by | 795,786 |
| diagram-guard-repair | 598,291 |
| diagram-triangle-guard | 1,348,752 |

Both unmodified checkers accepted every proof and rejected each
when the consequent was replaced by false. The [receipt](receipt.json)
pins the statements, challenges and streams. The kernel checks the
list, set, colouring and matching arguments. The proof uses no disk
catalogue and does no search over smaller repair moves.

The [ordered disk comparisons](../embedded/hinge_disks.py) check
the geometry separately. In the stock pair cf027 and cf035 the
two shifts are 3 and 7. Both disks use the single mark 0–1.
These concrete alignments are checked by a program. Instantiating
the theorem on the actual encoded lists still calls for a kernel
proof of those graph, mark and ring facts. The other three pairs
also reverse one ring, which needs separate transport. The
[complete proof experiment](../full/) still checks projected moves
individually. None of the counts above is an instruction saving
in that stream.

## Replay

Use two source directories, with the stock binaries built separately.
The producer patch is against the exact revision below. It changes
challenge definitions, proof generation and the challenge inventory.
All seven additional include files belong in the producer. No checker
or axiom change is required. From this directory run

```sh
set -eu
here=$PWD
work=$(mktemp -d)
git clone --branch four-color --single-branch https://git.olsak.net/mirek/Micromath.git "$work/stock"
git -C "$work/stock" checkout --detach a0be60c64bb4f63d30dc090b81d2820c3cb2d764
mkdir "$work/theory"
git -C "$work/stock" archive HEAD | tar -xf - -C "$work/theory"
(cd "$work/theory" && git apply --unidiff-zero --whitespace=error "$here/producer.patch")
cp ./*.inc "$work/theory/prover/four-color/"
make -C "$work/stock" build-axioms print-dump check-solution build/four-color/independent-check
make -C "$work/theory" definitions/build-four-color-finitary-challenge prover/prove-four-color-finitary
python3 replay.py "$work/stock" "$work/theory"
```

The two checkers receive the same bytes. The replay compares the
original 43 axiom declarations, counts instructions from the UMP
encoding and verifies the recorded digests. The additional test
`tools/proof-dev.py --no-build --mode verify four-color-finitary diagram-triangle-guard diagram-triangle-contract diagram-turn-by diagram-guard-repair`
in a producer tree with the checker targets built exercises saved
theory reuse. The broad upstream test suite is separate.
