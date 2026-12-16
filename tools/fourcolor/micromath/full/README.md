# Sharing witnesses in the full Micromath Four Colour proof

[The challenge](https://olsak.net/mirek/micromath-4-color/) states that
a finite graph drawn in the complex plane with continuous simple edges
meeting only at common endpoints has chromatic number at most four.
The starting dump is the published one-universe challenge. The final
equation is still `true = challenge(X,Y)`.

This experiment changes how proofs compose. It starts from Mirek Olšák’s
complete Micromath proof, with its plane-to-map argument following the
Hales–Thomassen route and its combinatorial argument following Gonthier
and collaborators. It keeps the classical coverage by 633 configurations.
The [original instructions and credits](https://git.olsak.net/mirek/Micromath/src/branch/four-color/prover/four-color/README.md)
and [reference data notice](https://git.olsak.net/mirek/Micromath/src/branch/four-color/prover/four-color/data/NOTICE.md)
describe that proof. The [public proof mirror](https://ar-1.tailfe8a95.ts.net/~mirek/four-color.ump.xz)
can change. Identify the input by its digest in [the receipt](receipt.json).
The upstream README describes an earlier, larger stream. All numbers here
compare the two files identified in the receipt.

## The law by hand

A fact is an equation `r = f(x,y)`. Suppose one proof has already
derived `r = f(x,y)` and the next proof asks for a fresh definition
`s = f(x,y)`. Use the old proof at that point and send every later
occurrence of the new name `s` to `r`. Freshness matters. This rule
never identifies two existing names merely because they might be equal.

For example, let the next four premises be

```text
s = f(x,y)    u = x(a,b)    v = y(a,b)    w = s(a,b)
```

With the same replacement throughout, these become

```text
r = f(x,y)    u = x(a,b)    v = y(a,b)    w = r(a,b)
```

The first substitution still gives `w = f(u,v)`. Reading the last
equation and conclusion in reverse gives the second substitution.
Both use one ordered input `(a,b)` for the two branches.

The induction invariant is that each live input slot has an earlier
proof of its equation with all names mapped. Initially the map fixes the
challenge and each equation is available. For an opaque name, allocate a
fresh name. For a definition, use the rule above if a witness is known,
otherwise allocate a fresh name and define it from the mapped operands.
These steps only extend the map. Projections and reflexivity commute with
the map. The two substitutions just shown preserve the invariant, even
when one of the source slots becomes the destination. The challenge
symbols remain fixed, so the final statement is literally unchanged.

[The composer](compose.cpp) also shares exact four-coordinate equations,
replaces a substitution by a primitive rule when its conclusion already
has that form, and removes facts and declarations outside the dependency
graph of the goal. It assigns short slot numbers to short-lived proofs.
It saves all four input references before an in-place update. Table
collisions can lose sharing opportunities. Every hit requires exact
field comparison.

## Which mathematics is shared?

The second input is the finitary `diagram-split-local` proof from the
triangular boundary transport experiment. Splitting one boundary edge
replaces `(a XOR b)::u` by `a::b::u` for distinct nonzero edge colours
`a,b`. The two sides have to use the very same suffix `u`.
The module starts with 134 equations shared literally with the host.
Each of its 479 subsequent starting equations is a fresh definition.
The composer rebuilds those definitions or obtains their old witnesses.
No module equation or module conclusion becomes an axiom.

The final proof retains 609,766 module instructions. The host part
uses 19,848 distinct premises from that prefix. It reads the results
of substitutions in that prefix 139,257,189 times.
The triangle transport conclusion itself drops out of the dependency
graph. Its supporting facts can be shared with the full proof.

The audit located these stock lemmas on paths from the retained
module prefix to the last theorem.

* `color-cases` at 593,225
* `color-xor-cancel` at 604,164
* `color-xor-commutative` at 603,819
* `matching-carrier` at 463,794
* `matching-empty` at 464,353
* `matching-selection-edges` at 563,665
* `matching-single-chord` at 472,875
* `matching-transport` at 541,488

For example, colour difference cancels upon repetition, recovering
the normalized colour. An order isomorphism carries a noncrossing
matching to another noncrossing matching. The triangle experiment
generates both facts. Here both reach the full challenge.

These statements and the original arguments are credited to the
Micromath development. The new operation reuses their exact
instances across two separately generated proofs.

In particular, this measures sharing of proof steps. The number of
configurations needed for coverage and the number of independent
reducibility arguments are unchanged. A geometric replacement would still
need the trace typing and palette laws, a lift of each contracted colouring,
projection of every successful extension, and the precise cyclic ring map
for the selected disks. A small dependency graph alone supplies none of
these hypotheses.

For instance, consider using the larger disk `cf035` to replace the
repair proof for `cf027`. In the intended order, subdivide an unmarked
boundary edge `xy` by `z` and join `z` to the third vertex `w` of its
triangle. Lift a contracted input by giving `z` a colour absent at
`x,y,w`. A successful large-disk output restricts to a proper colouring
of the smaller disk exactly when the two new differences are distinct.
So use the family of *all* valid such splits, with the old suffix shared.
For switching in the direction `a XOR b`, pair the two new active
positions together before a selection is made. Switching just one would
allow equal differences and destroy the restored edge. In either other
nonzero direction, the single active position keeps the old partner.

A replacement has to derive the smaller disk's goodness from the larger
disk's positive repair law and discharge the representation and contract
conditions for the actual disks. Only then could one remove the smaller
disk's independent proof and check the full challenge again. The present
artifact still contains both original arguments.

## Measurements

| Measure | Input | Composed proof | Reduction |
|---|---:|---:|---:|
| Instructions | 1,377,806,162 | 1,363,690,648 | 1.02% |
| Raw bytes | 24,237,631,016 | 15,539,641,137 | 35.89% |
| XZ bytes, same settings | 8,543,425,088 | 6,119,423,184 | 28.37% |

Both XZ measurements use XZ Utils 5.2.5 with
`-T6 --block-size=16MiB -1`. The original download
occupies 7,568,709,896 bytes.

After slicing, 58,946,762 substitution operands use a shared
definition witness. Of those, 13,880,276 reuse the result of a previous
substitution. These count premise occurrences, so two references to the
same earlier proof count twice.

The complete stream still has over a billion instructions. Timing for
the composition includes waiting for input and shared storage. Both
checkers ran on the same host concurrently. The comparison measures the
combined transformation, including slot allocation and dependency pruning.
It does not isolate a size benefit for the triangle module alone.

An instruction is a Micromath inference or symbol allocation. Counts exclude
END and byte sizes include the header and END. The proof graph itself uses
slot numbers of varying byte length. Fewer raw bytes need not reflect an
equal decrease in mathematical work. Timing and hashes are in the receipt.

## Recheck the delivered stream

Use a clean checkout of [Micromath](https://git.olsak.net/mirek/Micromath)
at `a0be60c64bb4f63d30dc090b81d2820c3cb2d764`, with Git, Make, C, C++17,
XZ and Python 3.10 or later. Set `UM` to its location. In this directory,
with the companion proof file available, run

```sh
make -C "$UM" build-axioms definitions/four-color/build-challenge \
  definitions/build-four-color-finitary-challenge check-solution \
  build/four-color/independent-check
xz -dc composed.ump.xz > composed.ump
python3 audit.py "$UM" composed.ump
```

[The audit](audit.py) rebuilds the exact challenge and checks its SHA-256,
then requires the full positive verdict from both unmodified checkers.
It reconstructs named finitary statements using ordered equations in the
module prefix. [The dependency scan](reaches.cpp) independently follows
the four premises of every substitution through slot reuse to the last
theorem. The audit identifies exact matches among the listed names.
It can miss equivalent presentations. The checkers alone decide validity.

## Regenerate

The large proofs and triangle prover patch stay outside the source tree.
The accompanying replay kit provides the finitary module and the patch
to reconstruct it. Use the original archive
`four-color.ump.xz` and the companion files `diagram-split-local.umd` and
`diagram-split-local.ump` identified in the receipt. Run in Bash.

```sh
set -euo pipefail
"$UM/build-axioms" --universes 1 initial.umd
"$UM/definitions/four-color/build-challenge" four-color initial.umd challenge.umd
c++ -O3 -std=c++17 compose.cpp -o compose
xz -dc four-color.ump.xz | ./compose challenge.umd 26 \
  diagram-split-local.umd diagram-split-local.ump > regenerated.ump
python3 audit.py "$UM" regenerated.ump
```

The optional module can be omitted to transform just the original
certificate. That produces a different byte stream. The composer accepts
the 32-bit part of the proof format, with sequential allocations, no future
symbol references, initialized theorem sources, and the challenge as the
last instruction. The cache exponent affects the output and is fixed here
for reproducibility. The temporary file holds 20 bytes per working node.

For a small test independent of the large files run
`python3 smoke.py "$UM"`. This checks a transformed Cantor–Bernstein
certificate, a second module, rejection of a modified premise, truncated
proofs and the distinction between an overwritten slot and its previous
occupant.

## Computer-only work

The name substitution argument above can be checked by hand. Replaying
the full classical configurations, discharging, witness and SAT arguments,
the exact module and all kernel instructions requires the computer in
this experiment. Reproducing the numerical measurements and checking all
dependency paths are also computer-only steps here. Universal geometric
supply by a small family of hand-checkable laws remains open.

## Which equations survive in the 599-million-step certificate?

The [Urban certificate](https://github.com/JUrban/Micromath/tree/528d028aee61e6c41dd87262654a1a61b6ff1476/prover/four-color)
and the full stream discussed above have the same one-universe Four
Colour challenge. The release examined here contains 599,155,587
instructions. It uses a different 647-disk collection. The following
is a dependency experiment on that pinned stream.

[The extractor](../embedded/urban_slice.cpp) follows the premises of
instruction 13,577,363. Applying one context Y to two alternatives
distributes over the alternatives. With `**` for composition the
[standalone replay](../embedded/hinge_context.py) reuses the result on
the guarded choice between the two hinge modes.

```text
((p AND folded) OR (q AND crossed)) ** Y
= ((p ** Y) AND (folded ** Y)) OR ((q ** Y) AND (crossed ** Y))
```

All four projections read the same context. The simple alternative
costs 134 instructions and the guarded expression costs 165. Both are
fresh challenges with definition extensions only. Both stock checkers
accepted each and rejected the altered targets. The meaning of the
guards and signs is checked separately in [the hinge laws](../embedded/README.md#two-triangles-and-one-shared-exterior).

[The scanner](../embedded/urban_scan.cpp) finds identical ordered
definition trees using the common 134-equation base. The following
positive matches all reach the last theorem, as independently traced
by [reaches.cpp](reaches.cpp).

| Disk | Six-disk exclusion symbol | Urban proof instruction |
|---|---:|---:|
| cf015 | 42026 | 29,633,282 |
| cf040 | 71875 | 37,352,192 |
| cf035 | 96673 | 472,931,817 |
| cf011 | 113665 | 28,684,016 |
| cf029 | 129756 | 34,938,412 |
| cf027 | 144711 | 472,897,855 |

Each smaller exclusion appears **before** its proposed larger supplier.
An exclusion also concludes a different statement from a positive
repair at a specified trace. The scan found no direct truth equation
at the queried positive predicate names. Aliases, implications and
other encodings can escape this test. Replacing the smaller argument
still requires a derivation in the finitary theory and a reordered proof
whose final challenge consumes it. No full-stream saving is claimed.

### Repeat the scan

Set URBAN to a checkout containing the pinned release and UM to the
built stock checkout from [the parent guide](../README.md). Run from
this directory, with Bash, zstd and a C++17 compiler.

```sh
set -eo pipefail
pin=528d028aee61e6c41dd87262654a1a61b6ff1476
git -C "$URBAN" archive "$pin" prover/four-color/certificates/599155587/frames |
  tar -xO | zstd -qdc > small.ump
echo 'bfcde34691c7f25f0673870ecb1d3134d923b0af2a8c620693fd5cfdcad10528  small.ump' | sha256sum -c -
challenge="$UM/definitions/four-color/www/challenge.umd"
"$UM/check-solution" "$challenge" small.ump
(cd "$(dirname "$challenge")" && "$UM/build/four-color/independent-check") < small.ump
python3 ../embedded/hinge_context.py "$UM" small.ump context
c++ -std=c++17 -O3 ../embedded/urban_scan.cpp -o scan
c++ -std=c++17 -O3 reaches.cpp -o reaches
./reaches 13577363 28684016 29633282 34938412 37352192 472897855 472931817 < small.ump
```

For the cross-reference, use the stock diagram batch producer and
`build/four-color/flip-certificate`. Preserve the input order.
The digest check protects the symbol numbers.

```sh
ids="cf015 cf040 cf035 cf011 cf029 cf027"
python3 "$UM/prover/four-color/experiment/diagram-batch.py" \
  --prepare-inputs-only --jobs 1 --configurations $ids \
  --input-cache "$PWD/inputs" --output "$PWD/prep"
for id in $ids
do
  printf '%s %s %s %s\n' "$PWD"/inputs/*/"$id"/{witness,diagram,lrat,structure}
done > manifest
"$UM/build/four-color/flip-certificate" --batch-exclusions manifest six
echo '9f3005354cbe2c8613985e98d75944328b9dc82bb8a8143596b7e0c3734a0e41  six.umd' | sha256sum -c -
./scan six.umd "$challenge" 3484 3491 42025 42026 71875 96673 113665 129756 144711 \
  41600 71659 96474 113500 129625 144550 < small.ump
```
