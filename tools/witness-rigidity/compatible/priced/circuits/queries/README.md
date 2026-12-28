# How many table entries must survive?

Take an arbitrary table f on n bits, with values in a nontrivial
commutative ring of characteristic two. Add h auxiliary bits. Require
the extended table E to agree with f when the auxiliary bits are all
one, and to equal its own subset transform. Thus E also lists the
coefficients of its multilinear representative.

Suppose each output can read at most q entries of f. Charge k reads
across a full pass, paying again at each new output. The exact feasibility
conditions are

$$
q\ge1,\qquad (2^h-1)q\ge 2^n-1,\qquad k\ge 3^n.
$$

| n | h | Minimum peak q | Minimum total k |
|---:|---:|---:|---:|
| 0 | 0 | 1 | 1 |
| 4 | 0 | infeasible | infeasible |
| 4 | 1 | 15 | 81 |
| 4 | 2 | 5 | 81 |
| 4 | 3 | 3 | 81 |
| 4 | 4 | 1 | 81 |

The same construction attains both minima. Necessity holds on **each
input table** for arbitrary nonlinear extensions, even allowing a
different certificate at every input and output. A certificate is a set
of entries whose values force that output among all possible tables.
This includes the queries on any deterministic adaptive path. Sufficiency
uses fixed lists with addition as the only operation on returned values.

## The equality case for arbitrary observations

There is a general reason that adaptivity cannot improve the total.
Take a vector of observations F on a product of alphabets with a common
alphabet A. Suppose that at every input, for each required coordinate
in a finite set P, some change to that coordinate alone changes the
vector. Other coordinates may be present, even infinitely many.

* The certificates for individual outputs must jointly cover P. A total
  of |P| reads forces a partition of P. Each read is sensitive for its
  unique output, hence belongs to every certificate for that output.
* At two inputs differing in one coordinate, suppose both totals equal
  |P|. Any block omitting the changed coordinate is still a certificate
  at the second input. Its counterpart there is contained in it by
  sensitivity. Reversing the argument gives equality. At most one
  block remains and is determined by the rest.
* Consequently equality everywhere is equivalent to factoring through
  one **fixed partition**. Change the finitely many required entries
  individually. All other changes preserve every optimal certificate.
  If the output sum equals a constant plus a sum of individual input
  charges, each output also has this form on its own block. Vary that
  block alone and subtract the two conservation identities.

This is `ReadPartition.rigid`, `factor` and `Conserves.difference`.
The [usual sensitivity and certificate measures](https://www.sciencedirect.com/science/article/pii/S030439750100144X)
motivate the first step. The rigidity conclusion concerns the sum of
separately charged certificates of a vector.

Equality at selected inputs has weaker consequences. On two bits,
(x AND NOT y, y AND NOT x) spends two reads at 00 and 11. The two
outputs exchange owners between those inputs. At 01 and 10 the minimum
total is three. The check below embeds this switch inside a valid
extension with n = h = 2, using nine or ten reads according to the table.

## The lower bound and all optimal extensions

Write S for a row of data bits and T for the auxiliary bits, interpreted
as sets, with full sets V and W. The joint subset transform fixes E.
Apply the subset transform in the first block a second time and use
its involution in characteristic two. At T = W the result is

$$
\sum_{T\subseteq W} E_f(S,T) = \sum_{U\subseteq S} f(U).
$$

Thus every U contained in S must be read somewhere in that row. Summing
over S costs at least $3^n$. The output at W needs f(S) itself. Removing
it from both sides leaves $2^{|S|}-1$ required entries for the other
$2^h-1$ outputs. Set S = V to obtain the peak bound.

Equality in the total forces equality in every row. The general theorem
now gives a fixed partition of the subsets of S into lists indexed by T.
Each output is the sum of its list plus its value at the zero table.
Given a partition and these offsets, checking the extension equations
at zero and the individual unit tables is necessary and sufficient
(`ExtensionQueries.optimal_iff`). This reduces validation of a proposed
affine scheme to a basis check. It includes a test of the boundary.

## One balanced construction

For each U choose a function $g_U$ from data positions to auxiliary
labels. Send f(U) in row S containing U to the unique output

$$
T = W\setminus g_U(S\setminus U).
$$

This always gives a valid extension. To see the fixed point, consider
one U and an output (S,T) with U contained in S. Its joint subset sum
counts the subsets of $S\setminus U$ whose labels cover $W\setminus T$.
If any required label is absent the count is zero. If any available
label is unrequested, toggling one such position pairs the choices.
Otherwise there are an odd number of nonempty choices in every label
class. The contribution therefore survives precisely at its assigned
output. The empty difference goes to W.

Naively cycling through labels can overload an output. With four bits
and two labels occurring twice each, nine nonempty subsets use both
labels, against an optimal five.

Instead, split the data positions into successive blocks of h positions
with a possibly shorter last block. For nonempty D = V ∖ U, find the first
block meeting D. Within that block use distinct labels. Assign every later
position a label already present in the intersection. To bound the list
length, give D a temporary address recording this block and the subset
of later positions in D. These addresses are used only for counting.

Even after deleting Z = V ∖ S from D, the visible labels together with Z
recover exactly which positions of the chosen block belonged to D.
Earlier blocks were empty and the address specifies the tail. Hence
two reads with the same S, T and address must coincide. The first
block uses $2^{n-h}$ addresses when $n>h$. The remaining blocks use
the same construction on $n-h$ positions. The resulting recurrence

$$
Q(n,h)=2^{n-h}+Q(n-h,h)\quad(n>h>0),\qquad
Q(n,h)=1\quad(0<n\le h)
$$

gives $Q(n,h)=\lceil(2^n-1)/(2^h-1)\rceil$. With zero data bits the
single boundary read suffices. With no labels a positive number of
data bits violates the lower bound.

When n = h this simplifies to a single lookup of f(S ∩ T) for
S ∪ T = V and zero otherwise. The [earlier one-lookup construction](../coincident)
uses strict comparability and a correction at the top. Both have peak
one. The union condition also minimizes the total.

## Prices, history and the model boundary

The same partition minimizes each row's sum of nonnegative input prices
in any ordered additive commutative monoid with monotone addition.
For a batch of complete rows I with free reuse and a cache C, the exact
set of necessary fresh entries is the union of their powersets minus C.
This statement concerns a cache of entries. A cache containing arbitrary
functions of f changes the model. For instance, caching the sum of a
list already supplies the corresponding output up to its known offset.
With unrestricted reuse the full table costs $2^n$ distinct reads.

[Coincident functions](https://www.tandfonline.com/doi/abs/10.1080/00207160.2010.509428)
supply the classical fixed point condition. Here the resource is local
access to arbitrary data under a prescribed restriction. The proofs
allow unlimited computation on observations. A succinct description
that correlates the data need not admit the single-entry changes used
in the lower bound. No circuit or P versus NP separation follows.

## Verification

Run `python3 -B check.py` in this directory. The control checks the
whole linear map on 78 parameter pairs through n = 10 and h = 7 and
460,688 combinations of batches and caches. It enumerates all 256
possibly nonlinear sections at n = 1 and h = 2, and all pairs of Boolean
outputs on one through three bits. Of the 2,652 everywhere detecting
pairs on three bits, 32 attain minimum total at every input and 208
have different partitions at different tight inputs.

From `lean/mettapedia` run

```sh
lake build Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesCache Mettapedia.Combinatorics.WitnessRigidity.ExtensionQueriesForm
lake env python3 -B ../../tools/witness-rigidity/replay.py ReadPartitionAudit ExtensionQueriesAudit
lake env python3 -B ../../tools/witness-rigidity/compatible/priced/audit.py
```

The general results are in `ReadPartition` with suffixes `Cover`,
`Stability`, `Rigidity`, `Conservation` and `Prices`. In `ExtensionQueries`,
`exact_budget` and `no_adaptive_gain` combine the certificate lower
bounds with `coding`, `bounded` and `section_of_labels`. The reuse and
price results are `Optimal.batch`, `Optimal.price` and `simultaneous`.
