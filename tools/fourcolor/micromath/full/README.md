# Sharing witnesses in the full Micromath Four Colour proof

[The challenge](https://olsak.net/mirek/micromath-4-color/) states that
a finite graph drawn in the complex plane with continuous simple edges
meeting only at common endpoints has chromatic number at most four.
The starting dump is the published one-universe challenge. The final
equation is still `true = challenge(X,Y)`.

[Seven exclusions from three repairs](#seven-exclusions-from-three-repairs)
gives a complete proof in **564,291,779 instructions**. Replacing four
separate repairs by instances of the same triangle theorem saves
626,292 instructions against seven original repairs in the same order.
The original coverage and final challenge are unchanged.

## Sharing equations across the entire proof

The [triangle application](../triangle/stock/) and Josef Urban's
[599,155,587-instruction certificate](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/README.md)
use the same one-universe challenge. The table compares each complete
proof before and after the same equation-sharing pass. The last column
uses Zstandard 1.4.8, one thread at level 3 on one stream per proof.
Urban's published distribution uses a different split into frames.

| Complete argument | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Urban's input | 599,155,587 | 10,485,894,858 | 5,143,551,371 |
| Triangle application | 615,921,027 | 7,091,133,777 | 3,716,311,306 |
| Urban with equation sharing | **587,207,188** | 6,760,974,351 | 3,547,002,867 |
| Triangle with equation sharing | **588,326,170** | 6,773,585,654 | 3,553,491,243 |
| Both exclusions from one guarded repair | **588,208,011** | 6,772,034,465 | 3,551,570,304 |

The joint proof uses 10,947,576 fewer instructions than the published
input. With sharing on both sides, the joint proof costs 1,000,823
extra instructions. The mathematical gain is that one repair now
supplies both exclusions. Classical coverage remains in both proofs.

[Scheduling later equations earlier](#proving-an-equation-before-naming-it)
reduces both instruction counts further.

### One repair with two actual consumers

The earlier substitution at cf027 alone leaves a second
marked repair of cf035 in the host. We can replace both exclusions
at once. The two modules prove the same guarded equation for cf035
on the same stock disk. Only the first copy needs to survive.
The common equation is upstream of the exclusions, so neither branch
depends on the other exclusion. In particular the order in which the
host first uses the two exclusions no longer matters.

```text
                   stock cf035 guarded repair
                          row 15,884,245
                        /                \
  triangle law + same exterior            |
                     |                    |
            cf027 exclusion         cf035 exclusion
              17,130,785              17,130,827
                     \                    /
                      complete challenge
```

[The audit](check_join.py) identifies the guard by its definition
tree in **each source module**, follows their common image under
equation sharing, then traces substitution premises in the emitted
stream. Both exclusions use that image. Only the cf027 branch uses
the three triangle laws. Cutting the premises of both exclusions
makes all four tracked facts disappear from the final dependency
trace. The host guards at 34,508,380 and 36,309,166 were pruned.
This measures the indicated derivations. It does not imply a lower
bound on other proofs or a change to the Lean catalogue.

Both unmodified checkers accepted the single output stream and
rejected a changed consequent. The [receipt](join.json) records
the inputs, uncompressed proof digest and counts. All numbers are
for ordinary MiPROOF, with no imported theorem or extra axiom.
The joint result saves 118,159 instructions against the previous
one-substitution version with equation sharing.

### Reproduce the joint proof

Use the [stock disk preparation](../triangle/stock/#reproduce-the-disk-proofs)
through `check_disks.py` with `--controls` to obtain `review/module2`
and `review/control6`. The latter supplies reference definitions
to identify the shared guard. Only the two modules and the original
complete proof go into the composer. Set `UM`, `challenge` and
`small.ump` as in [the scan](#repeat-the-scan). In this directory run

```sh
set -euo pipefail
review="$work/review"
module="$review/module2"
parent="$work/parent"
python3 -B check_join.py "$UM" "$review" "$parent" generate
c++ -O3 -std=c++17 -Wall -Wextra -Werror compose.cpp -o compose
./compose "$challenge" 28 \
  --join "$module/challenge.umd" "$module/proof.ump" 472897855 \
    25187367 25585933 25922591 25938411 27199823 \
  --join "$parent/challenge.umd" "$parent/proof.ump" 472931817 25175274 \
  --host 34508380 36309166 < small.ump 2> join.log |
  zstd -q --single-thread -3 -o joined.ump.zst
python3 -B check_join.py "$UM" "$review" "$parent" verify joined.ump.zst join.log
```

Each `--join` takes the module challenge, its proof, a host row
and optional module rows for tracing. The composer checks the
equation at each cut after mapping symbols. It rejects duplicate
cuts and unused replacements. The final validators take the original
challenge directly from stock.

### What gets reused

Suppose an earlier inference proves `a = f(b,c)`. When a later module
introduces a fresh name `d = f(b,c)`, all its uses of d can use a
instead. If the result already has a name, all four symbols must agree
for the proof to be reused. Projections and reflexivity can supply
some equations directly. The [composer](compose.cpp) keeps the first
witness across module boundaries, checks symbol equality on hash hits
and fails explicitly on table exhaustion. A backwards traversal retains
only premises of the final theorem and definitions of the names they
use. Slots can then be recycled after the last use. The unchanged
Micromath checkers see just one ordinary proof.

[The verification](check_intern.py) checks the uncompressed digest and
statistics against the [receipt](intern.json). Both checkers accepted
both streams and rejected a changed consequent. The three triangle
lemmas reach the final equation through the exclusion at output row
16,802,382. Cutting the premises of that row removes all three from
the dependency trace. The trace measures use, while the two checkers
validate the proofs. This comparison concerns instruction counts and
bytes. It gives no speed bound or additional Lean certificate savings.

### Repeat the sharing comparison

Start with the unmodified stock checkout, `small.ump` and `challenge`
from [the scan](#repeat-the-scan) and the [direct proof](../triangle/stock/#reproduce-the-complete-proof)
as `direct.ump`. Run from this directory. The table at exponent 28
has three times 2²⁸ entries. Allow about 20 GB for the composer and
12 GB for a temporary dependency graph, placed in `TMPDIR` when set.

```sh
set -euo pipefail
python3 smoke.py "$UM"
c++ -O3 -std=c++17 -Wall -Wextra -Werror compose.cpp -o compose
./compose "$challenge" 28 --intern 16065033 16078273 16890482 16890854 \
  < direct.ump 2> direct.log | zstd -q --single-thread -3 -o shared.ump.zst
python3 check_intern.py "$UM" direct shared.ump.zst direct.log
./compose "$challenge" 28 --intern < small.ump 2> control.log |
  zstd -q --single-thread -3 -o control.ump.zst
python3 check_intern.py "$UM" control control.ump.zst control.log
```

The optional row numbers refer to the unoptimized joint argument. They
enable tracing without changing the output. The large proof streams
can be regenerated from these inputs.

## Proving an equation before naming it

The [one guarded repair](#one-repair-with-two-actual-consumers)
survives a second kind of sharing. Two passes yield a complete
**575,495,198-instruction** proof. That is 23,660,389 fewer steps
than the published input. Applying both passes to the control as
well makes the control shorter by 1,033,027 instructions. This
comparison separates the cost of the new mathematical argument
from the benefit of scheduling. The classical coverage proofs
remain in both streams.

| Complete proof after sharing | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Urban, one pass | 576,045,689 | 6,646,369,301 | 3,487,543,399 |
| Joint repair, one pass | 576,901,499 | 6,656,676,943 | 3,493,558,267 |
| Urban, two passes | 574,462,171 | 6,629,602,655 | 3,481,573,718 |
| Joint repair, two passes | 575,495,198 | 6,641,116,048 | 3,485,245,862 |

Suppose the proof introduces a fresh name with `d = f(x,y)` and
later proves `e = f(x,y)`. If the second proof is independent of d,
we can prove the equation first and use e wherever d would have
appeared. This eliminates the definition and can expose many further
equalities. A circular exchange would be invalid. A derived equation
may omit d yet depend on a projection that mentions d.

[The scheduler](schedule.cpp) inspects a window of 2²³ rows. It follows
all four premises of a substitution and the declarations behind direct
symbol references. It emits a candidate's predecessors in dependency
order only after the entire search succeeds. It preserves the last row,
numbers fresh symbols in their new order, and delays slot recycling
until the next window. A search exceeding the depth or size limit leaves
the original definition available. [Composition](compose.cpp) then
shares equalities again and drops unused work. The resulting stream
uses the ordinary Micromath rules throughout.

[The receipt](schedule.json) identifies the inputs via
[join.json](join.json) and [intern.json](intern.json), both passes,
six tracked rows and the output digests. Both the stock verifier and
the independent checker accept the original challenge and reject a
changed target. A separate dependency test finds both exclusions in
the final proof. Cutting those two rows disconnects the shared repair
and its three transport lemmas. This is a test of how the proof uses
those lemmas. It does not show that they are logically indispensable.

### Replay the two passes

Use `joined.ump.zst` from [the joint proof](#reproduce-the-joint-proof)
and `control.ump.zst` from [the comparison](#repeat-the-sharing-comparison).
The optional row numbers follow the shared guard, the three lemmas and
the two conclusions. A nonzero limit instead scans whole windows through
that prefix and emits just diagnostics.

```sh
set -euo pipefail
c++ -O3 -std=c++17 -Wall -Wextra -Werror schedule.cpp -o schedule
python3 -B schedule_test.py "$UM"

schedule_pass() {
  local src="$1" dst="$2"
  shift 2
  local -a rows=("$@") image=()
  if (( ${#rows[@]} )); then
    # Trace the prefix to obtain the row numbers for the sharing pass.
    zstd -qdc "$src.ump.zst" |
      ./schedule "$challenge" 8388608 33554432 "${rows[@]}" 2>"$dst.prefix" ||
      test "$?" = 141
    mapfile -t image < <(awk '/^row/{print $4}' "$dst.prefix")
    test "${#image[@]}" = "${#rows[@]}"
  fi
  zstd -qdc "$src.ump.zst" |
    ./schedule "$challenge" 8388608 0 "${rows[@]}" 2>"$dst.schedule" |
    ./compose "$challenge" 28 --intern "${image[@]}" 2>"$dst.compose" |
    zstd -q --single-thread -3 -o "$dst.ump.zst"
}

schedule_pass joined joint1 15884245 16305826 16318980 17130426 17130785 17130827
schedule_pass joint1 joint2 14628533 15014251 15025867 15788518 15788810 15788840
schedule_pass control control1
schedule_pass control1 control2
for kind in joint control; do
  python3 -B check_schedule.py "$UM" "$kind" "${kind}2.ump.zst" \
    --logs "${kind}"{1.schedule,1.compose,2.schedule,2.compose}
done
```

The prefix scan deliberately stops reading once the rows are known.
Exit 141 from the decoder is allowed only on that diagnostic pipeline.
[Small tests](schedule_test.py) cover a hidden dependency, an independent
derivation, overwritten slots, malformed input and a change of window
that prevents moving the later proof.

## Shorter substitutions in the complete proof

The same equation can have several proofs. Two laws shorten those
proofs *after* scheduling and sharing. Both work by substitution in
ordinary Micromath. The joint proof now uses **570,704,642 instructions**,
28,450,945 fewer than the 599,155,587 in the published stream.

| Complete proof | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Urban with the same reductions | 569,707,872 | 6,592,632,575 | 3,464,200,065 |
| One guarded repair with two consumers | 570,704,642 | 6,603,874,874 | 3,467,328,744 |

The reductions save 4,790,556 instructions on the scheduled joint
proof. The mathematical change still costs 996,770 steps relative to
the equally optimized control. The [ledger](reduce.json) gives digests,
sizes and the images of the six proof rows. Both streams prove the same
one-universe challenge. The smaller of the two uses the original
configuration arguments.

**Prove neutrality once per operator.** Write T for truth and & for
conjunction. Given a name d = F(x,y) and a proof T = d & T, we want
T = F(x,y). Instead of identifying T with the name first, prove
F = F & T as a binary function by substituting into the right unit law
for the first projection. Prove T = T(x,y) by weakening a constant
diagonal. Substitution then gives

    T = d & T = F(x,y) & T(x,y) = F(x,y).

The implementation looks for the actual unit and diagonal proofs.
It uses symbols 3 and 8 for & and T in this challenge. This rule
fired 572,135 times on the joint input.

**Avoid folding a name twice.** Suppose a law H = F(A,B) and proofs
p = A(u,v), q = B(u,v) let us fold d = F(p,q) to d = H(u,v).
A later equation w = H(u,v) can now be folded to w = d(X,Y) on
projections and unfolded to w = F(p,q). Use the law for H directly
on w = H(u,v) instead. The rule checks both pairs of arguments and
the identity of the original proof of d = F(p,q). This shortcut
occurred 490,603 times on the joint input. These two counts refer to
candidate applications before pruning unreachable instructions.

### Replay the shorter substitutions

Start with the outputs and logs of [the two passes](#replay-the-two-passes).
The [small tests](reduce_test.py) include three changes of arguments
where the shortcut must stay disabled.

```sh
set -euo pipefail
c++ -O3 -std=c++17 -Wall -Wextra -Werror compose.cpp -o compose
python3 -B reduce_test.py "$UM"
for kind in joint control; do
  mapfile -t rows < <(awk '/^input row/{print $6}' "${kind}2.compose")
  zstd -qdc "${kind}2.ump.zst" |
    ./compose "$challenge" 28 --reduce "${rows[@]}" 2>"$kind.reduce" |
    zstd -q --single-thread -3 -o "${kind}3.ump.zst"
  python3 -B check_schedule.py "$UM" "$kind" "${kind}3.ump.zst" \
    --reduced --reduce-log "$kind.reduce" \
    --logs "${kind}"{1.schedule,1.compose,2.schedule,2.compose}
done
```

The check compares the uncompressed digest, verifies the two dependency
paths for the joint proof, checks the original conclusion with both
checkers and requires both to reject a changed conclusion. Compression
sizes use Zstandard 1.4.8 on each complete stream.

## Sharing symmetries across all applications

The complete joint proof uses **567,596,656 instructions**, 31,558,931
fewer than the [published proof](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/README.md).
The [record](commute.json) includes the scheduled inputs, output digests
and six proof locations. The same substitutions also shorten the control.

| Complete proof | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Original configuration arguments | 566,603,817 | 6,572,643,694 | 3,446,959,769 |
| One guarded repair with two consumers | 567,596,656 | 6,598,387,281 | 3,459,946,256 |

Sharing the repair costs 992,839 extra instructions here. Sharing
equations and algebraic laws accounts for the overall savings. All
sizes in this table use one Zstandard 1.4.8 stream at level 3 per
proof. The published distribution uses separate frames.

Take a law H = F(A,B) of binary functions and a particular argument
pair (x,y). Write a = A(x,y) and b = B(x,y). To prove w = H(x,y)
one usually presents w = F(a,b) with both arguments.

* **Interchange.** If the proof already contains F(X,Y) = F(Y,X),
  first derive H = F(B,A) by substituting A and B. Every application
  may now use the earlier equation w = F(b,a). The names of both
  arguments and the result have to agree.
* **Unused argument.** If F(X,Y) = F(X,X), derive H = F(A,A) once.
  At an application use w = F(a,a) and the very same proof of
  a = A(x,y) twice. The second coordinate works in the same way.
  A direct earlier proof of H = F(A,A) suffices as well.

[The composer](compose.cpp) also uses these laws when naming new
expressions. It specializes a fresh unassumed symbol to the first
projection throughout its scope. Such a name cannot occur in the
original challenge. These are ordinary derivations from the input
equations. No implicit symmetry or new checker rule is needed.
In the joint run there were 8,393,509 interchanges at a fold and
1,305,227 folds with one repeated argument before unused steps were
discarded. A use need not save an instruction.

### Replay the symmetry pass

Use the outputs of [the two scheduling passes](#replay-the-two-passes).
The option `--commute` includes the shorter substitutions above.
The [small tests](commute_test.py) exercise each direction and change
the law, result or premise order independently.

```sh
set -euo pipefail
c++ -O3 -std=c++17 -Wall -Wextra -Werror compose.cpp -o compose
python3 -B commute_test.py "$UM"
for kind in joint control; do
  mapfile -t rows < <(awk '/^input row/{print $6}' "${kind}2.compose")
  zstd -qdc "${kind}2.ump.zst" |
    ./compose "$challenge" 28 --commute "${rows[@]}" 2>"$kind.commute" |
    zstd -q --single-thread -3 -o "$kind.commute.ump.zst"
  python3 -B check_schedule.py "$UM" "$kind" "$kind.commute.ump.zst" \
    --commute --reduce-log "$kind.commute" \
    --logs "${kind}"{1.schedule,1.compose,2.schedule,2.compose}
done
```

The two checkers accept both complete streams and reject a mutation
of the target. For the joint proof, cutting the two exclusions removes
the repair and the three corresponding transport equations from the
final proof's dependencies.

## Reusing the edge argument

A small part of the proof was still doing the same mathematics once
per edge. The [disk change](../triangle/stock/#the-geometry-by-hand)
has 33 edges before the change and 35 after it. Only one old edge
disappears. Exactly three new edges meet the inserted vertex.

1. Map old names to themselves by default. Of the 15 names only ten
   require a branch. A branch is justified by an equality or a
   disequality, proved once for the form of the test.
2. Each edge is an **unordered** pair. From equality of two such
   pairs derive the two possible endpoint orders once per direction
   of transport. Prove that the required predicate survives both orders.
   Substitute an ordinary edge into that proof.
3. Treat the lost edge and the three incident edges separately. Keep
   the same paired choices at the split, including the requirement that
   the two new differences be distinct. The single contraction used by
   both disks is still the identification of 0 with 1.

The [change to the proof generator](chart.patch) reduces the standalone
module from 27,200,337 to 26,324,071 instructions. Both versions use
the same input disk and prove the same exclusion. After sharing and
discarding unused instructions in the complete proof, the saving is
551,384. [The record](chart.json) follows the guard, three transport
lemmas and both consumers through each transformation.

| Complete proof | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Original repairs with the same general optimizations | 566,603,817 | 6,572,643,694 | 3,446,959,769 |
| Shared repair with reused edge laws | 567,045,272 | 6,592,825,832 | 3,456,025,568 |

The shared repair costs 441,455 instructions relative to this control.
It saves 32,110,315 instructions relative to
[Urban's published stream](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/README.md).
The first comparison isolates the mathematical change. The second
includes general proof optimizations. Both sizes in the last column
use a single Zstandard 1.4.8 stream at level 3.

### Replay the reused edge laws

Start with fresh directories. Follow the [disk build](../triangle/stock/#reproduce-the-disk-proofs)
through the copy of the `.inc` files. Immediately after that copy,
while still in `triangle`, run

```sh
(cd "$work/theory" && git apply --unidiff-zero --whitespace=error "$here/../full/chart.patch")
```

Continue with `disk_terms.py`, the build and preparation of all six
inputs. Replace the final `check_disks.py` invocation with

```sh
python3 -B stock/check_disks.py "$UM" "$work/theory" "$work/inputs" "$work/review" \
  --controls --out "$work/chart-disks.json"
```

In `full`, use the original `small.ump` and `challenge` from the
[joint build](#reproduce-the-joint-proof). Compile `compose` and
`schedule` and define [the schedule_pass function](#replay-the-two-passes).
Use the following row numbers for the new module. The final check
scans both inputs for the common guard, checks the row translations
and the dependencies of the conclusion, and runs both checkers on the
original and changed goals.

```sh
set -euo pipefail
review="$work/review"
module="$review/module2"
parent="$work/parent"
python3 -B check_chart.py "$UM" "$review" "$parent" generate
./compose "$challenge" 28 \
  --join "$module/challenge.umd" "$module/proof.ump" 472897855 25187367 25585933 25922591 25938411 26323558 \
  --join "$parent/challenge.umd" "$parent/proof.ump" 472931817 25175274 \
  --host 34508380 36309166 <small.ump 2>chart.join |
  zstd -q --single-thread -3 -o joined.ump.zst
schedule_pass joined joint1 15884258 16305843 16318997 16524296 16524655 16524697
schedule_pass joint1 joint2 14628614 15014365 15025981 15220792 15221069 15221099
mapfile -t rows < <(awk '/^input row/{print $6}' joint2.compose)
zstd -qdc joint2.ump.zst |
  ./compose "$challenge" 28 --commute "${rows[@]}" 2>joint3.compose |
  zstd -q --single-thread -3 -o joint3.ump.zst
python3 -B check_chart.py "$UM" "$review" "$parent" verify "$work/theory" joint3.ump.zst .
```

## Using one coordinate of an equation

Suppose an earlier proof shows `F = F(p,p)`, with p the first or the
second projection. If `u = p(a,b)`, then there are two interchangeable
ways to obtain the same H.

```text
H = F(a,b)       H = F(u,u)
```

For example, substitute a,b into `F(x,y) = F(x,x)`. The first
projection on a,b gives a, so a proof of `H = F(a,a)` also proves
`H = F(a,b)`. The reverse direction is just as useful. In both
directions an ordinary substitution uses four premises, with the
projection equation used twice. No assumption that F ignores an
argument is built into the checker.

The pass looks for an earlier proof of the other form with the
**same H**, the same F and the same selected coordinate. It also
checks that the projection and the law for F are available. A cache
collision can lose a candidate. It cannot remove a premise. The
[small examples](axis_test.py) check each direction and coordinate
and deliberately break the matches.

| Complete proof | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Original repairs | 564,872,238 | 6,562,146,432 | 3,440,110,544 |
| Shared repair for cf035 and cf027 | 565,323,234 | 6,568,367,130 | 3,440,952,326 |

Relative to [the preceding pass](#reusing-the-edge-argument) this
removes 1,722,038 instructions in the shared proof and 1,731,579 in
the control. The shared proof is 33,832,353 instructions below
[Urban's 599,155,587](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/README.md).
The paired control isolates the cost of changing the mathematics.
One repair now serves both exclusions at an extra 450,996 instructions.
Both runs use the same one-universe challenge, including the original
coverage proof. Sizes above use one Zstandard 1.4.8 stream at level 3.
The [record](axis.json) gives digests, counts and translated row numbers.

### Replay the coordinate pass

Use the [shared repair](#reusing-the-edge-argument) through
`joint2.ump.zst` and the [original repairs](#replay-the-two-passes)
through `control2.ump.zst`. Run the following in a fresh output
directory with those files and their logs, or use distinct names as
below. Keep the tool paths and variables from the preceding recipes.
The two checkers accept both complete streams and reject a mutation
of the target. For the shared proof the audit also traces the common
guard through the join, both schedules and the last substitution pass.

```sh
set -euo pipefail
c++ -O3 -std=c++17 -Wall -Wextra -Werror compose.cpp -o compose
python3 -B axis_test.py "$UM"
mkdir axis-logs
cp chart.join joint{1,2}.{schedule,compose} axis-logs/
mapfile -t rows < <(awk '/^input row/{print $6}' joint2.compose)
zstd -qdc joint2.ump.zst |
  ./compose "$challenge" 28 --axis "${rows[@]}" 2>axis-logs/joint3.compose |
  zstd -q --single-thread -3 -o joint.axis.ump.zst
python3 -B check_chart.py "$UM" "$review" "$parent" verify "$work/theory" \
  joint.axis.ump.zst axis-logs --axis
zstd -qdc control2.ump.zst |
  ./compose "$challenge" 28 --axis 2>control.axis |
  zstd -q --single-thread -3 -o control.axis.ump.zst
python3 -B check_schedule.py "$UM" control control.axis.ump.zst \
  --axis --reduce-log control.axis \
  --logs control{1.schedule,1.compose,2.schedule,2.compose}
```

## Using one triangle theorem twice

Split a boundary edge of a triangular face, and join the new vertex
to the opposite corner. The [triangle theorem](../triangle/#proof-by-hand)
transports the repair back across this operation. In both of the
following applications the original and split disks have the same
marked edges in the common names.

| Original | Split | Ring sizes | Edges | Contraction marks |
|---|---|---|---|---|
| cf027 | cf035 | 9 to 10 | 33 to 35 | 0–1 |
| cf269 | cf293 | 13 to 14 | 50 to 52 | 2–3, 2–8, 1–2 |

For the second application use the three marks of the actual
exclusions in the host. The catalogue by itself gives a different
single mark. The [input builder](marks.py) reconstructs the two
graphs and the ordered triples, checking their geometries against
the pinned source. Its copy of cf293 for the generation of inputs
changes only the list of marks. All labels below start at zero.

```text
cf269      0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21
cf293      0 1 2 3 4 5 6 7 8 9 12 10 11 13 15 16 17 18 19 20 21 22

cf269 rim  9    10 13 12 20 19 18 21 16 17 14 15 8
cf293 rim  9 14 12 13 11 21 20 19 22 17 18 15 16 8
```

Turn each stored list four places to the left. The edge 9–10 of the
first disk becomes the path 9–14–12. Vertex 14 also joins vertex 3.
All four names used by the marks stay fixed, including 8 on the
rim. To check disjointness the [producer](marks.patch) chooses an
endpoint outside those four names and eliminates membership in the
marked set one edge at a time. The same proof of transport now
applies to a larger rim and several marks sharing a vertex.

The cf293 repair comes from the original proof. The new cf269
exclusion depends on that repair, the chart and the general transfer
law. [The dependency audit](check_marks.py) follows ten rows, including
the two general equations shared across both applications. It checks
that each parent repair occurs in both of its exclusions, that each
chart reaches the intended smaller disk and that all four exclusions
reach the unchanged final theorem. Stopping the trace at those four
rows removes all the tracked repair dependencies.

| Complete proof with the same optimizations | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Original repairs | 564,872,238 | 6,562,146,432 | 3,440,110,544 |
| One transferred repair | 565,323,234 | 6,568,367,130 | 3,440,952,326 |
| Two transferred repairs | 565,348,860 | 6,564,305,744 | 3,450,524,098 |

With the [second transfer](marks.json) the proof uses two repairs
for four exclusions. The additional transfer costs 25,626 instructions
and saves 4,061,386 raw bytes. The compression figures use Zstandard
1.4.8, single thread, level 3. Classical coverage and the final
one-universe challenge are unchanged.

### Replay both transfers

First follow [the reused edge laws](#replay-the-reused-edge-laws)
through `check_chart.py ... generate`. Keep that producer, the stock
tree, the two modules and `small.ump`. From `full`, build a separate
producer for the second application. Use absolute paths and fresh
directories. The producer uses the same source revision as the
original. The checker uses the unchanged stock tree.

```sh
set -euo pipefail
full=$PWD
second="$work/second"
marked="$work/marked"
mkdir "$second"
git -C "$UM" archive HEAD | tar -xf - -C "$second"
(
  cd "$second"
  git apply --unidiff-zero --whitespace=error "$full/../triangle/producer.patch"
  cp "$full"/../triangle/*.inc prover/four-color/
  git apply --unidiff-zero --whitespace=error "$full/../triangle/stock/producer-stock.patch"
  cp "$full"/../triangle/stock/*.inc prover/four-color/
  git apply --unidiff-zero --whitespace=error "$full/chart.patch"
  git apply --unidiff-zero --whitespace=error "$full/marks.patch"
)
python3 -B marks.py "$UM" terms "$second"
make -C "$second" definitions/build-four-color-finitary-challenge \
  prover/prove-four-color-finitary build/four-color/flip-certificate
python3 -B marks.py "$UM" generate "$second" "$marked" small.ump
```

Use the [same schedule function](#replay-the-two-passes) and binaries
as above. For each parent module track both its repair
and its exclusion. The original host equation for each
replacement is checked during the join.

```sh
d="$marked/module2"
./compose "$challenge" 28 \
  --join "$module/challenge.umd" "$module/proof.ump" 472897855 25187367 25585933 25922591 25938411 26323558 \
  --join "$parent/challenge.umd" "$parent/proof.ump" 472931817 25175274 \
  --join "$marked/p293.umd" "$marked/p293.ump" 190453201 20179868 \
  --join "$d/challenge.umd" "$d/proof.ump" 163562151 36350393 37284356 37620602 37636451 38398112 \
  --host 34508380 36309166 163561975 190453041 474058392 <small.ump 2>combined.join |
  zstd -q --single-thread -3 -o combined.ump.zst
schedule_pass combined comb1 15884304 16305889 16319043 16524342 16524701 16524743 20538993 20539153 23255523 23255742
schedule_pass comb1 comb2 14628005 15014048 15025664 15220475 15220752 15220782 19178663 19178791 21708648 21708818
mapfile -t rows < <(awk '/^input row/{print $6}' comb2.compose)
zstd -qdc comb2.ump.zst |
  ./compose "$challenge" 28 --axis "${rows[@]}" 2>comb3.compose |
  zstd -q --single-thread -3 -o comb3.ump.zst
python3 -B check_marks.py "$UM" "$work/theory" "$review" "$parent" \
  "$second" "$marked" . comb3.ump.zst
```

The two checkers accept the complete stream and reject the altered
challenge. No linked module or external lemma is an additional axiom.

## One direction per unordered edge

If a map respects an undirected edge in one direction, the reversed
edge follows by symmetry of unordered pairs. Its status in the
contraction set also follows by symmetry. A single proof with two
free endpoints suffices to do this for every edge of both disks.
The [producer](reverse.patch) also proves once how a fixed predicate
moves across an equality. Each concrete vertex now uses a substitution.
The two inputs to the earlier triangle theorem are unchanged.

The first child module falls from 26,324,071 to 26,292,221 instructions
and the second from 38,398,644 to 38,316,592. Some work in the
separate modules was already shared in the combined proof, so these
differences cannot simply be added.

| Complete one-universe proof | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Original repairs after coordinate sharing | 564,872,238 | 6,562,146,432 | 3,440,110,544 |
| [Only cf027 via cf035](single.json) | 565,295,344 | 6,567,994,948 | 3,440,788,293 |
| [Also cf269 via cf293](reverse.json) | 565,292,929 | 6,563,746,367 | 3,449,881,688 |

Adding the second application now saves **2,415 instructions** and
4,248,581 raw bytes compared with the first application alone.
Compression with the same single-thread level-three settings costs
9,093,395 more bytes in this comparison. Against the optimized
original repairs the two applications together still cost 420,691
instructions. Most of the saving of 33,862,658 instructions from
[Urban's 599,155,587](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/README.md)
comes from general transformations of the Olšák and Urban proof.
The mathematical change is the removal of two independent repairs.
The original coverage argument is still used.

### Replay the two measurements

Repeat [the first producer build](#replay-the-reused-edge-laws)
in a fresh tree. Immediately after applying `chart.patch`, run the
following from the triangle directory before rebuilding.

```sh
(cd "$work/theory" && git apply --unidiff-zero --whitespace=error "$here/../full/reverse.patch")
```

Generate the disks with controls and the output option as there.
In `full` follow [the second build](#replay-both-transfers) in
another fresh tree. Add the same patch after `marks.patch` and
before the `terms` invocation, with

```sh
(cd "$second" && git apply --unidiff-zero --whitespace=error "$full/reverse.patch")
```

Replace the parent generation and the final marked generation by
the two commands below. The checker tree stays unchanged. Use the
original `small.ump`, compiled binaries, absolute path variables
and [schedule function](#replay-the-two-passes) as before.

```sh
set -euo pipefail
review="$work/review"
module="$review/module2"
parent="$work/parent"
python3 -B check_chart.py --reverse "$UM" "$review" "$parent" generate
python3 -B marks.py "$UM" generate "$second" "$marked" small.ump --reverse
d="$marked/module2"
first=(
  --join "$module/challenge.umd" "$module/proof.ump" 472897855 25187367 25585933 25922591 25938411 26291706
  --join "$parent/challenge.umd" "$parent/proof.ump" 472931817 25175274
)
last_pass () {
  local previous=$1 final=$2
  local -a rows
  mapfile -t rows < <(awk '/^input row/{print $6}' "$previous.compose")
  zstd -qdc "$previous.ump.zst" |
    ./compose "$challenge" 28 --axis "${rows[@]}" 2>"$final.compose" |
    zstd -q --single-thread -3 -o "$final.ump.zst"
}
./compose "$challenge" 28 "${first[@]}" \
  --host 34508380 36309166 <small.ump 2>chart.join |
  zstd -q --single-thread -3 -o joined.ump.zst
schedule_pass joined joint1 15884260 16305845 16318999 16503600 16503959 16504001
schedule_pass joint1 joint2 14628618 15014369 15025985 15199701 15199978 15200008
last_pass joint2 joint3
python3 -B check_chart.py --reverse "$UM" "$review" "$parent" verify "$work/theory" joint3.ump.zst .
./compose "$challenge" 28 "${first[@]}" \
  --join "$marked/p293.umd" "$marked/p293.ump" 190453201 20179868 \
  --join "$d/challenge.umd" "$d/proof.ump" 163562151 36350393 37284356 37620602 37636451 38316058 \
  --host 34508380 36309166 163561975 190453041 474058392 <small.ump 2>combined.join |
  zstd -q --single-thread -3 -o combined.ump.zst
schedule_pass combined comb1 15884304 16305889 16319043 16503644 16504003 16504045 20518284 20518444 23202324 23202543
schedule_pass comb1 comb2 14628005 15014048 15025664 15199380 15199657 15199687 19157431 19157559 21654214 21654384
last_pass comb2 comb3
python3 -B check_marks.py --reverse "$UM" "$work/theory" "$review" "$parent" \
  "$second" "$marked" . comb3.ump.zst
```

Both replays check the row dependencies at the original equations and
in the final stream. Both checkers accept the unchanged challenge and
reject the changed goal. The intermediate files can be regenerated
from the indicated inputs.

## Seven exclusions from three repairs

A fourth application of the same triangle theorem adds a third
independent parent. In the [ordered chart](branches.py), the triangle
in cf252 is at positions 8, 9 and 5. Map its disk by
`0 1 2 3 6 4 5 7 8 9 11 ... 21`. Replace edge (8,9) by a new rim
vertex 10 joined to the three images. This gives cf281. The marks
are the pairs (2,8), (2,3) and (0,2). The proof transports one
compatible witness back to cf252.

```text
parent repair      direct exclusion       consumers of the triangle law
    cf219  ----------> cf219                cf182, cf192
    cf293  ----------> cf293                cf269
    cf281  ----------> cf281                cf252
```

[The audit](check_branches.py) finds the same cf281 repair at
instruction 20,894,605 of the original slice and 35,091,068 of the
derived module. In the complete proof both resolve to row 26,049,277.
The general law and guard are rows 19,225,182 and 19,236,227. The
instantiated guard at 26,720,561 and the shared repair feed cf252
at 26,720,705. All seven exclusions reach the final equation. Cutting
them from the dependency trace removes the other nine tracked rows.

| Complete proof of the same one-universe challenge | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| [Olšák and Urban, distributed frames](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/README.md) | 599,155,587 | 10,485,894,858 | 3,675,545,862 |
| [Seven original repairs in the same order](seven_separate.json) | 564,918,071 | 6,566,189,607 | 3,453,227,553 |
| [Three repairs and four transfers](seven.json) | **564,291,779** | **6,559,131,271** | 3,443,087,922 |

The same-order control isolates a saving of **626,292 instructions**,
7,058,336 raw bytes and 10,139,631 compressed bytes. The two runs use
the same passes and one Zstandard stream each. Against the previous
[five-exclusion proof](#five-exclusions-from-two-repairs) this saves
228,087 instructions and 667,377 raw bytes. The compressed file
grows by 143,922 bytes.

The total decrease of 34,863,808 instructions from the distributed
proof includes general optimizations. The seven conclusions and all
classical coverage obligations remain. The Lean ledger is unchanged.

### Replay seven exclusions

Use the setup for [five exclusions](#replay-five-exclusions). Before
its shell block, prepare one more marked producer, keeping the
same stock checkout and the same original proof.

```sh
set -euo pipefail
scope=seven
q="$work/pair"
mkdir -p "$q/um"
git -C "$UM" archive HEAD | tar -xf - -C "$q/um"
(
  cd "$q/um"
  git apply --unidiff-zero --whitespace=error "$full/../triangle/producer.patch"
  cp "$full"/../triangle/*.inc prover/four-color/
  git apply --unidiff-zero --whitespace=error "$full/../triangle/stock/producer-stock.patch"
  cp "$full"/../triangle/stock/*.inc prover/four-color/
  for patch in chart marks reverse; do
    git apply --unidiff-zero --whitespace=error "$full/$patch.patch"
  done
)
python3 -B branches.py "$UM" "$q" prepare --pair
make -C "$q/um" definitions/build-four-color-finitary-challenge \
  prover/prove-four-color-finitary build/four-color/flip-certificate
python3 -B branches.py "$UM" "$q" modules --pair
./slice 172406256 "$q/proof/p281.umd" < small.ump > "$q/proof/p281.ump"
./slice 151968618 "$q/proof/p252.umd" < small.ump > "$q/proof/p252.ump"
```

Now run [the shared replay block](#replay-five-exclusions) with
`scope=seven`. It checks both the transferred and separate repairs
against the original challenge and tests a changed goal.

## Five exclusions from two repairs

Two different starting repairs now use **one and the same transfer
theorem in the complete proof**. The first is the marked repair of
cf219. Its two new consumers are cf182 and cf192. The second is cf293
and the additional consumer is cf269. In each transfer the concrete
chart identifies the retained triangle and the images of the marked
edges. The common law transports a joint witness. The three charts
remain separate.

```text
   cf219 repair ----+--------------------------- cf219
                    |       +-- chart 182 ------ cf182
                    +-------+-- chart 192 ------ cf192
    common law + guard -----^-------+
                                    |
   cf293 repair ----+---------------+-- chart 269 -- cf269
                    +------------------------------- cf293
```

[The audit](check_branches.py) checks the source equations and follows
the 12 proof rows across both scheduling passes, slot overwrites and
the final substitutions. The common law and its guard end at rows
19,226,739 and 19,237,784. The two retained repairs are rows
16,881,550 and 22,374,153. The conclusions at rows 16,881,655,
19,506,236, 19,765,417, 22,374,261 and 23,888,950 all reach the
final challenge. Cutting those five conclusions in the dependency
trace makes the other seven rows unused. The control restores all five
original repairs in the same insertion order and uses the same subsequent
passes. In that run each of the five conclusions uses only its own repair
among the tracked rows.

| Complete proof of the same challenge | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| [Olšák and Urban, distributed frames](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/README.md) | 599,155,587 | 10,485,894,858 | 3,675,545,862 |
| [General optimizations, original order](#using-one-coordinate-of-an-equation) | 564,872,238 | 6,562,146,432 | 3,440,110,544 |
| [Five separate original repairs](five_separate.json) | 564,911,253 | 6,563,465,202 | 3,451,637,824 |
| [Two repairs and three transfers](five.json) | **564,519,866** | **6,559,798,648** | 3,442,944,000 |

The same-order saving from the transfers is **391,387 instructions**,
3,666,554 raw bytes and 8,693,824 compressed bytes. Against the general
optimizations in the original order this saves 352,372 instructions
and 2,347,784 raw bytes. The single compressed file grows by 2,833,456
bytes on that comparison. The distributed reference uses separate frames.

The total decrease of 34,635,721 instructions from the distributed
proof includes general optimizations. This remains a proof with
classical coverage. The pattern changes three local derivations in
the Micromath stream. All five exclusions are still present. Neither
the Lean certificate ledger nor the coverage theorem changes here.

### Replay five exclusions

Use [the three-exclusion preparation](#replay-the-three-exclusions)
through the three calls to `slice`. Keep the same `t`, `p`, `full`,
`work`, `challenge`, `UM` and binaries. Follow the marked producer
portion of [the reverse-orientation preparation](#replay-the-two-measurements)
to obtain `second` and `marked` through the call to
`marks.py ... generate ... --reverse`. Define
[schedule_pass](#replay-the-two-passes) in the same shell.
Leave `scope` unset for the five exclusions alone.

```sh
set -euo pipefail
a="$t/182/module2"
b="$t/192/module2"
d="$marked/module2"
scope=${scope:-five}
[[ $scope = five || $scope = seven ]]
for variant in shared separate; do
  out="$work/$scope-$variant"
  mkdir "$out"
  opts=()
  if [[ "$variant" = shared ]]; then
    children=(
      --join "$a/challenge.umd" "$a/proof.ump" 101816085 35007357 35921636 36257495 36273279 36990889
      --join "$b/challenge.umd" "$b/proof.ump" 110600995 34974303 35892978 36229284 36245158 36977338
    )
    last=(--join "$d/challenge.umd" "$d/proof.ump" 163562151 36350393 37284356 37620602 37636451 38316058)
  else
    python3 -B - "$d/challenge.umd" "$challenge" "$out/p269.umd" <<'PY'
from pathlib import Path
import sys
from marks import CHILD, digest, in_host, require
goal, host, statement = map(Path, sys.argv[1:])
require(digest(goal)[0] == CHILD, "cf269")
statement.write_bytes(in_host(goal.read_bytes(), host.read_bytes()))
PY
    ./slice 163562151 "$out/p269.umd" < small.ump > "$out/p269.ump"
    children=(
      --join "$p/p182.umd" "$p/p182.ump" 101816085
      --join "$p/p192.umd" "$p/p192.ump" 110600995
    )
    last=(--join "$out/p269.umd" "$out/p269.ump" 163562151)
    opts=(--separate)
  fi
  more=()
  hosts=(101815907 110600845 130333830 163561975 190453041)
  if [[ $scope = seven ]]; then
    opts+=(--seven "$q")
    hosts+=(151968441 172406106)
    more=(--join "$q/proof/p281.umd" "$q/proof/p281.ump" 172406256 20894755)
    if [[ $variant = shared ]]; then
      u="$q/module/module2"
      more+=(--join "$u/challenge.umd" "$u/proof.ump" 151968618 35091068 36013068 36349490 36365285 37140446)
    else
      more+=(--join "$q/proof/p252.umd" "$q/proof/p252.ump" 151968618)
    fi
  fi
  ./compose "$challenge" 28 --join "$p/p219.umd" "$p/p219.ump" 130333982 20103825 \
    "${children[@]}" --join "$marked/p293.umd" "$marked/p293.ump" 190453201 20179868 \
    "${last[@]}" "${more[@]}" --host "${hosts[@]}" \
    < small.ump 2>"$out/combined.join" |
    zstd -q --single-thread -3 -o "$out/combined.ump.zst"
  mapfile -t rows < <(awk '/^(cut|input) .*becomes/{print $NF}' "$out/combined.join" | sort -nu)
  schedule_pass "$out/combined" "$out/comb1" "${rows[@]}"
  mapfile -t rows < <(awk '/^input row/{print $6}' "$out/comb1.compose")
  schedule_pass "$out/comb1" "$out/comb2" "${rows[@]}"
  mapfile -t rows < <(awk '/^input row/{print $6}' "$out/comb2.compose")
  zstd -qdc "$out/comb2.ump.zst" |
    ./compose "$challenge" 28 --axis "${rows[@]}" 2>"$out/comb3.compose" |
    zstd -q --single-thread -3 -o "$out/comb3.ump.zst"
  python3 -B check_branches.py "$UM" "$t" "$out" "$out/comb3.ump.zst" \
    --five "$second" "$marked" "${opts[@]}"
done
```

Both complete streams passed the stock and independent checkers.
Both checkers also rejected the changed goal. The recorded raw digests
are independent of the Zstandard encoder.

## One repair for three exclusions

Both cf182 and cf192 have a boundary triangle that grows into cf219.
In each case subdivide the edge ab by z and join z to the third vertex c.
The two triangles are in different places. The three marked edges
survive in both pictures.

| Input | Ordered a, b, c in input | z in cf219 | Ring lengths |
|---|---|---:|---|
| cf182 | 17, 18, 6 | 20 | 13 to 14 |
| cf192 | 15, 16, 5 | 18 | 13 to 14 |

The [two maps](branches.py) compare the whole edge set, the order
around the boundary up to reversal and the marks. The identifiers in
the original catalogue select different contracts from the ones used
in the proof stream. Reconstruct the latter from the actual guards.
The three lists are 23,24,31 for cf182, 23,24,32 for cf192 and
24,25,31 for cf219. All give the same three edges 2–9, 2–8, 0–2
in the disk coordinates. Each occurrence of the transfer uses the
same colouring on the shared part. The [triangle law](#the-law-by-hand)
explains why this carries an exclusion back to the shorter ring.

Here the larger proof goes first. Its guarded repair at row 16,881,537
directly supplies cf219. One transfer theorem at 19,226,806 and its
guarded form at 19,237,852 feed two different comparisons. Together
with the same repair these give cf182 and cf192. All numbers refer to
the final uncompressed one-universe stream.

| Exclusion | Comparison | Conclusion |
|---|---:|---:|
| cf219 | original | 16,881,642 |
| cf182 | 19,506,103 | 19,506,251 |
| cf192 | 19,765,319 | 19,765,431 |

The [audit](check_branches.py) resolves overwritten slots, checks the
dependencies and follows the three conclusions to the original challenge.
Cut those three conclusions in the dependency graph and all five
preceding rows in this account become unused. In the control the
three conclusions each use only their own repair among the tracked
rows. This tests that sharing actually occurs in the complete proof.

| Complete proof of the same challenge | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| [Olšák and Urban, distributed frames](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/README.md) | 599,155,587 | 10,485,894,858 | 3,675,545,862 |
| [Original order, general optimizations](#using-one-coordinate-of-an-equation) | 564,872,238 | 6,562,146,432 | 3,440,110,544 |
| [Parent first, three original slices](branches_separate.json) | 564,913,616 | 6,560,024,201 | 3,451,297,157 |
| [Parent first, two transfers](branches.json) | 564,761,018 | 6,558,238,032 | 3,447,553,207 |

At equal order the transfer saves **152,598 instructions**, 1,786,169
raw bytes and 3,743,950 compressed bytes. Compared with general
optimizations alone in the original order it saves **111,220 instructions**
and 3,908,400 raw bytes, while costing 7,442,663 more compressed bytes.
So the improvement in mathematical reuse survives both comparisons
in steps. Most of the difference from the distributed proof comes
from general proof transformations. The coverage argument stays intact.
The new runs use Zstandard 1.4.8, single thread, level 3. The distribution
uses separate frames. Compressed sizes measure the respective files.

### Replay the three exclusions

Use Bash in this directory. Set `UM` to the clean Micromath
`four-color` checkout at `a0be60c64bb4f63d30dc090b81d2820c3cb2d764`.
Use the [stock binaries and reference inputs](../triangle/stock/#reproduce-the-disk-proofs)
including `family-blocks`, `swap-cost`, `flip-certificate` and both
checkers. Obtain `small.ump` and `challenge` from [the scan](#repeat-the-scan).
Set `work` to an empty directory. Use absolute paths.

```sh
set -euo pipefail
full=$PWD
t="$work/three"
mkdir "$t"
for i in 182 192; do
  b="$t/c$i"
  mkdir "$b"
  git -C "$UM" archive HEAD | tar -xf - -C "$b"
  (
    cd "$b"
    git apply --unidiff-zero --whitespace=error "$full/../triangle/producer.patch"
    cp "$full"/../triangle/*.inc prover/four-color/
    git apply --unidiff-zero --whitespace=error "$full/../triangle/stock/producer-stock.patch"
    cp "$full"/../triangle/stock/*.inc prover/four-color/
    for patch in chart marks reverse; do
      git apply --unidiff-zero --whitespace=error "$full/$patch.patch"
    done
  )
done
python3 -B branches.py "$UM" "$t" prepare
for i in 182 192; do
  make -C "$t/c$i" definitions/build-four-color-finitary-challenge \
    prover/prove-four-color-finitary build/four-color/flip-certificate
done
python3 -B branches.py "$UM" "$t" modules
c++ -O3 -std=c++17 ../embedded/urban_slice.cpp -o slice
c++ -O3 -std=c++17 compose.cpp -o compose
c++ -O3 -std=c++17 schedule.cpp -o schedule
p="$t/proof"
./slice 130333982 "$p/p219.umd" < small.ump > "$p/p219.ump"
./slice 101816085 "$p/p182.umd" < small.ump > "$p/p182.ump"
./slice 110600995 "$p/p192.umd" < small.ump > "$p/p192.ump"
```

Define [schedule_pass](#replay-the-two-passes) in the same shell.
Retain the logs for each run. Both runs use the same parent slice,
insertion order, host checkpoints and subsequent passes.

```sh
for variant in shared separate; do
  out="$work/$variant"
  mkdir "$out"
  opts=()
  if [[ "$variant" = shared ]]; then
    a="$t/182/module2"
    b="$t/192/module2"
    children=(
      --join "$a/challenge.umd" "$a/proof.ump" 101816085 35007357 35921636 36257495 36273279 36990889
      --join "$b/challenge.umd" "$b/proof.ump" 110600995 34974303 35892978 36229284 36245158 36977338
    )
  else
    children=(
      --join "$p/p182.umd" "$p/p182.ump" 101816085
      --join "$p/p192.umd" "$p/p192.ump" 110600995
    )
    opts=(--separate)
  fi
  ./compose "$challenge" 28 --join "$p/p219.umd" "$p/p219.ump" 130333982 20103825 \
    "${children[@]}" --host 101815907 110600845 130333830 \
    < small.ump 2>"$out/combined.join" |
    zstd -q --single-thread -3 -o "$out/combined.ump.zst"
  mapfile -t rows < <(awk '/^(cut|input) .*becomes/{print $NF}' "$out/combined.join" | sort -nu)
  schedule_pass "$out/combined" "$out/comb1" "${rows[@]}"
  mapfile -t rows < <(awk '/^input row/{print $6}' "$out/comb1.compose")
  schedule_pass "$out/comb1" "$out/comb2" "${rows[@]}"
  mapfile -t rows < <(awk '/^input row/{print $6}' "$out/comb2.compose")
  zstd -qdc "$out/comb2.ump.zst" |
    ./compose "$challenge" 28 --axis "${rows[@]}" 2>"$out/comb3.compose" |
    zstd -q --single-thread -3 -o "$out/comb3.ump.zst"
  python3 -B check_branches.py "$UM" "$t" "$out" "$out/comb3.ump.zst" "${opts[@]}"
done
```

The check uses the raw proof digest even when given a compressed
stream. Both checkers accept the unchanged challenge and reject the
altered goal. The branch proofs only change the generator. No new
checker rule or external hypothesis enters the stream.

## Direct application of the triangle theorem

[One repair proves two exclusions](../triangle/stock/) gives an
alternative proof of the complete challenge. It uses the actual
cf035 repair theorem to derive the cf027 repair. The direct proof
does not take cf027 witness data or check a list of projected moves.
The geometric and matching argument fits on
[page 50](../../../../papers/benxiv/goertzel_4cp.pdf#page=50).

| Complete stream | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Urban, original layout | 599,155,587 | 10,485,894,858 | 5,143,551,371 |
| Same proof, layout control | 599,153,894 | 6,892,488,564 | 3,610,561,202 |
| Projected moves | 614,510,702 | 7,073,613,983 | 3,707,757,225 |
| Direct theorem | 615,921,027 | 7,091,133,777 | 3,716,311,306 |

The [direct measurement](../triangle/stock/direct.json) uses the same
one-universe challenge and compression settings as the [projection
experiment](projected.json). The stock and independent checkers took
52.42 and 49.79 seconds in one concurrent replay. Comparing with the
layout control isolates the cost of the new argument. It adds
16,767,133 instructions and 105,750,104 compressed bytes. The benefit
is one fewer independent repair. The number of configurations required
for coverage stays the same.

## A projected repair in the complete proof

The same split of a triangle used to change a diagonal in a coloured
cylinder can transport repair choices between disks. We used the
[stock producer](https://git.olsak.net/mirek/Micromath/src/commit/a0be60c64bb4f63d30dc090b81d2820c3cb2d764/prover/four-color)
and [Josef Urban's full certificate](https://github.com/JUrban/Micromath/tree/528d028aee61e6c41dd87262654a1a61b6ff1476/prover/four-color)
for two distinct jobs. The former checks a new exclusion of cf027.
The latter supplies all its consumers through to the original plane
graph theorem. The change eliminates a separate search for cf027's
switches. The kernel still checks a concrete repair for cf027.

### How to check the transport by hand

Split edge xy into xz and zy in a boundary triangle xyw and join z
to w. Write a and b for the new differences and c for a XOR b.
For matching marks on the two disks, give z a colour absent at x, y,
w. Every contracted input for the old disk then lifts. A successful
uncontracted colouring restricts precisely when a and b differ.

Fix a switch direction d. Among the positions with difference unequal
to d, take an arbitrary old noncrossing matching. In direction c insert
one adjacent pair. Both ends of the new pair switch together, keeping
the old sum c. In direction a or b only one of the new positions is
active. Give it the old partner. Switching it adds d to the old sum.
All remaining partners use the same cyclic order. This extends each
matching **before** choosing the switch. Project that choice and the
entire suffix back together. The old edge stays proper in all three
directions. Applying this argument in proof order transports every
required move, with a proper restriction at each terminal word.

[The compiler](../embedded/project_disk.py) checks the marked graph
map, orientation, palette changes, pairing lifts and predecessor order.
It reads the larger witness only. An omitted larger target must have an
actual direct colouring. For cf023 it recovered 195 such words absent
from the proof rows. The fourth pair tested that case after developing
the rule on the first three. No smaller disk's repair search is invoked.
The exact projection is still subject to the stock proof checker.

| Source → target | Retained words | Direct ends | Moves | Standalone instructions |
|---|---:|---:|---:|---:|
| cf035 → cf027 | 485 | 204 | 857 | 25,028,805 |
| cf015 → cf011 | 457 | 281 | 599 | 25,187,472 |
| cf040 → cf029 | 442 | 271 | 575 | 25,145,047 |
| cf023 → cf020 | 4,122 | 2,230 | 7,887 | 26,220,538 |

Each row was exported separately from a clean finitary exclusion
challenge with zero admissions and accepted by both checkers. These
counts include separate copies of the supporting theory. Adding them
would overcount the cost of a batch. Only the first row enters the
complete stream in this experiment.

### Where the equations agree

The finitary producer proves the absence of a bad candidate. This is
a guarded repair statement. Given code validity, a contracted colouring,
palette normalization and a trace in the correct space, the code is
good at that trace. A code is good if, when valid, its decoded disk is
good. The latter requires a proper extension somewhere in every closed
family containing the input. This is stronger information than the final
exclusion of a configuration from a minimal counterexample.

[The extractor](../embedded/guarded.py) recovers the six guarded proofs
by following four-premise substitutions back through recycled slots. It
adds only definitions to the one-universe challenge. The goals are built
independently from the stock diagram terms with the indicated marks.
Both checkers accepted every slice and rejected its altered target.

| Disk | Urban instruction | Extracted instructions | Marks |
|---|---:|---:|---|
| cf011 | 28,683,848 | 4,374,030 | stock |
| cf015 | 29,633,106 | 4,364,335 | stock |
| cf027 | 34,508,380 | 4,179,242 | three marked edges |
| cf029 | 34,938,244 | 4,345,591 | stock |
| cf035 | 36,309,166 | 4,379,407 | three marked edges |
| cf040 | 37,352,018 | 4,509,592 | stock |

The change of marks is decisive for this particular chart. The
alternative contracts decoded from vertex bit paths are
{1–8, 1–12, 1–2} on cf027 and {3–9, 3–5, 0–3} on cf035, in zero-based
stock vertex names. The unmarked edge 5–7 downstairs needs unequal
ends. Its image 5–10–9 upstairs has equal ends because the marks force
5, 3 and 9 to have the same colour. A palette permutation cannot fix
this. Both contracted input spaces are nonempty. The stock pair instead
marks 0–1 on each disk, and the lift works.

So the module uses the **stock** repair for cf035 to generate the
cf027 moves. It replaces the **exclusion** at Urban row 472,897,855.
The composer checks all four equation fields and permits the host to
use only the module's public definitions and this last result. It rejects
a mismatched cut or a replacement outside the final dependency graph.
An independent forward scan confirms that output row 15,480,529 reaches
the final theorem. The old three-edge candidate equation at 34,508,380
no longer matches syntactically. This scan does not test extensional
equality of arbitrary expressions.

### Full challenge and control

| Stream | Instructions | Raw bytes | Zstandard bytes |
|---|---:|---:|---:|
| Urban input | 599,155,587 | 10,485,894,858 | 5,143,551,371 |
| Same rewriting and slot layout without the cut | 599,153,894 | 6,892,488,564 | 3,610,561,202 |
| With projected cf027 | 614,510,702 | 7,073,613,983 | 3,707,757,225 |

All three full proofs pass both unmodified checkers on the identical
challenge. The [measurement record](projected.json) includes the
digests, standalone proofs and dependency counts. Compression used Zstandard 1.4.8, level 3, one thread and
one file per stream. The distributed frames use different settings.
Reassigning slots accounts for the byte saving. Against the control the
replacement costs 15,356,808 more instructions and 97,196,023 more
compressed bytes. The cut retains 15,480,529 module instructions and
displaces 123,721 other instructions on net. The two checkers took
49.85 and 48.74 seconds in one concurrent replay of the replacement.
The control took 48.52 and 48.30 seconds. These measurements do not
establish a faster verification algorithm.

[Positive triangle repair](../triangle/) proves the transport
in the finitary theory for any two graphs with the indicated edge
and ring correspondence. [The direct proof](../triangle/stock/)
instantiates the theorem on the two marked disks and replaces the
projected moves. Both experiments retain the same discharging and
give no additional Lean certificate removals.

### Reproduce the cut

Start with the pinned stock build, the checked Urban input
`small.ump` and `challenge` from [the scan below](#repeat-the-scan).
Run in this directory in a fresh working copy with Bash. The producer
uses whitespace-delimited manifests. Its Python scripts require a built
stock checkout and the reference configuration data. Source preparation
below requests just cf035.

```sh
set -euo pipefail
python3 "$UM/prover/four-color/experiment/diagram-batch.py" \
  --prepare-inputs-only --jobs 1 --configurations cf035 \
  --input-cache "$PWD/parent" --output "$PWD/prepare"
python3 ../embedded/project_disk.py "$UM" parent/*/cf035/witness module
echo 'bc1628030f37ce5d114832976023ca2e436080ecfc78b296c9c7e01fc1605fce  module/challenge.umd' | sha256sum -c -
echo 'e139e9de6e6ff3cdf556d7b5d1c7256acde4229b4638e248fc269a0cb31fe7a3  module/proof.ump' | sha256sum -c -
c++ -O3 -std=c++17 compose.cpp -o compose
c++ -O3 -std=c++17 reaches.cpp -o reaches
./compose "$challenge" 23 module/challenge.umd module/proof.ump 472897855 \
  < small.ump > projected.ump
./compose "$challenge" 23 --layout-only < small.ump > layout.ump
echo '804a70e207125878e7d3da9a02f3bbdfd313a2315607b6c9cc7a351211095f25  projected.ump' | sha256sum -c -
echo '6f7a648b7e9e6291233d9d63a0c8ac22a67417ec9aa7323ce0231ba94969ca05  layout.ump' | sha256sum -c -
./reaches 15480529 < projected.ump
for proof in projected.ump layout.ump
do
  "$UM/check-solution" "$challenge" "$proof"
  (cd "$(dirname "$challenge")" && "$UM/build/four-color/independent-check") < "$proof"
done
for proof in small.ump projected.ump layout.ump
do
  zstd --single-thread -3 -qc "$proof" | wc -c
done
```

For the other three standalone checks use the corresponding source
witness and `--small 11`, `--small 29` or `--small 20`, each in a
fresh directory. For the guarded extraction first build the stock
six-disk `six.umd` as below, then run

```sh
python3 ../embedded/guarded.py "$UM" small.ump six.umd guards
./reaches 28683848 29633106 34508380 34938244 36309166 37352018 < small.ump
```

## Earlier composition with the original proof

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

The [direct replacement](../triangle/stock/) uses the larger disk's
positive law and discharges these hypotheses. The earlier artifact
measured below still contains both original arguments.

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
other encodings can escape this test. [The guarded extraction](#where-the-equations-agree) instead targets
the negated candidate predicates. This recovers the six implications,
including two with different contracts. The full substitution above
works at the exclusion level.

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
