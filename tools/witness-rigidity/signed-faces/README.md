# Signed faces and shifted parity on seven sites

Write χₙ = X₁⋯Xₙ and P(z) = ∏ᵢ(1+zᵢXᵢ), with z ∈ {0,1,−1}ⁿ. Count distinct words z. The coefficients in a linear combination are arbitrary rationals. A **legal shift** in this calculation is any rational outside {−3,−1,1,3}, including zero.

## Result

**At least 36 words are needed for χ₇ + c at every legal shift.** The calculation recomputes the six-site minimum from first principles. It leaves attainment at 36 and the four excluded shifts open here.

There are exactly **600,240** size-23 supports on six sites for legal shifts, in 50 orbits. Of these, 52,320 work for every shift. The others have unique shifts, with 187,560 for each of ±5, 80,640 for each of ±7, and 5,760 for each of ±9. The [50 representatives with coefficients](orbits.txt) encode the whole list.

This is an exhaustive computer-assisted argument. A [short incidence proof](#a-second-proof-using-only-word-widths) replaces the final pair search using only word widths. Lean checks the incidence implication and now proves the [six-site lower bound of 23](#unconditional-six-site-lower-bound-in-lean) independently of the catalogue. The catalogue itself is computed separately in C++. A second verification uses exact rational Python.

A separate [paper proof](#seven-sites-from-the-gap-alone) now uses only the six-site floor and the gap in widths. It reduces a hypothetical 35-set to a decomposition of the pairs of seven sites into triples.

## Reproduce

Use a C++17 compiler with unsigned 128-bit integers and Python 3.10 or later. Run in this directory with assertions enabled.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic catalogue.cpp -o catalogue
./catalogue > six.txt
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic verify.cpp -o verify
./verify < orbits.txt > expanded.txt
cmp six.txt expanded.txt
python3 -B profiles.py six.txt
python3 -B pairs.py six.txt
sha256sum six.txt
```

The SHA-256 of `six.txt` with LF newlines is `0642494a87cd197f5f1c39fc4dd9ee21e5dff259df8397e1069139ec84f557b0`.

For a quick check, run just `verify.cpp` on `orbits.txt`. It checks the identities, ranks and pair obstruction and expands the catalogue. Completeness requires the search in `catalogue.cpp`. The two programs produce byte-identical lists. The Python calculation independently recovers the coefficients from the unweighted list.

Each line lists a set of 23 integers in increasing order. Read each integer in base three with six digits, least significant digit first. Digits 0,1,2 encode 0,+1,−1. Rows are sorted lexicographically by the integer tuples. Progress and counts go to standard error. The intermediate number of span tests can vary with the choice of orbit representatives.

## A deletion law

Apply the linear functional Lₐ(1) = −a, Lₐ(Xᵢ) = 1 at one site, where a is 0,1 or −1. The target χₙ + c becomes χₙ₋₁ − ac. A word with digit zᵢ becomes its projection multiplied by zᵢ − a. In particular the words avoiding a at this site must project to a spanning family for a legal shift. Projections may repeat or coefficients may cancel.

If the preceding minimum is m, all three deletions have length at least m, counted with multiplicity. Their lengths sum to twice the number N of words. Consequently N ≥ ⌈3m/2⌉. Deleting a most frequent symbol at each site leaves at most ⌊2N/3⌋ entries.

| Sites | Sizes searched | Spanning sets by size, for at least one legal shift |
| ---: | --- | --- |
| 3 | 0 through 6 | 5 gives 2, 6 gives 624 |
| 4 | 8 through 10 | 9 gives 690, 10 gives 147,432 |
| 5 | 14 through 15 | 14 gives 1,360, 15 gives 630,800 |
| 6 | 21 through 23 | 23 gives 600,240 |

Missing sizes in the search interval give zero. Each row also excludes all smaller sizes by induction. At three sites all subsets through size six are tried directly.

## Why the enumeration covers every support

At four, five and six sites the longest required most-frequent-symbol deletion has length 6, 10 and 15, respectively. These are one above the preceding minima 5, 9 and 14. So it suffices to keep the preceding spanning **sets** through one extra word and the minimum sets with one word duplicated. At six sites a 23-set can have no 14-word deletion at a particular site. Keeping only tight deletions there would leave a gap.

1. Choose a site and a symbol with globally largest frequency. Move them to the first site with symbol 0 or +1. Signed permutations of the other sites take this deletion to one catalogue representative. These operations preserve the family since a sign change negates the shift after normalizing the leading coefficient. Try every lift to the two nondeleted symbols. A duplicated word must use both.
2. Suppose k deletions have been chosen. The known set consists exactly of the words whose first k symbols differ somewhere from the chosen prefix p. For the next symbol b, project the known words avoiding b. The resulting multiset must agree **exactly** with the part of a catalogue row outside prefix p. The remaining entries of that row have prefix p. Lift just those entries, in every possible way, to symbols other than b. This gives the invariant for k+1.
3. At the end only the one word p can be missing. Complete to N if possible, check the frequencies and test the rational span. Restore whole orbits of successful supports.

The frequency checks keep ties. The number of unseen words cannot exceed the number of completions of p. After choosing b, the digit counts contributed at later sites by the new entries are fixed before lifting. The code rejects overflows of the global maximum. It also checks that later deletions could match a catalogue row. A missing hash excludes a match, and a hash collision merely allows an extra candidate. The actual joins compare multisets.

## Why modular elimination is exact

Use the multilinear monomial basis. A word with t nonzero symbols has Euclidean norm 2^(t/2). At most 15 columns through five sites give total t ≤ 75. At six sites each symbol occurs at most N−14 ≤ 9 times in each position. The total t over the chosen columns is therefore at most 6·18 = 108.

Consider the ranks after adjoining 1, χ, or χ plus one of the four excluded shifts, including the test with both 1 and χ. Every relevant minor has absolute value at most √10 · 2⁵⁴ by Hadamard, strictly below 2⁶¹−1. The code checks this Mersenne prime by Lucas–Lehmer. All those ranks are preserved modulo the prime.

Eliminate proper nonconstant monomials first, then the top monomial. A top pivot gives χ plus some constant after normalization. A pure constant residual makes every shift possible. Otherwise the shift is unique and must be tested against the four exceptions. These conditions are precisely rank comparisons of the kinds above.

## From two projections to a contradiction

At seven sites 2N ≥ 3·23. At N = 35 every column must have counts 12,12,11, giving two length-23 deletions. Their projections must be distinct within each deletion, since any collision leaves at most 22 distinct words. They are linearly independent for the same minimality reason. Thus their coefficients are unique for a specified target.

Let a,b be the two symbols of frequency 12 and h the remaining symbol. Use U for the deletion of a and V for the deletion of b. All 11 h-words give distinct common projections. Each such common word w must satisfy

    (h−b) λᵁ_w(−ac) = (h−a) λⱽ_w(−bc),

where λᵁ(t) represents χ₆+t in U and likewise for V. Indeed both coefficients arise from the same original coefficient by multiplication by h−a and h−b, respectively. Extra common projections can occur and need not satisfy this identity.

The Python check solves for the possible shifts and coefficients by rational elimination on all 64 sign assignments, independently of the monomial rank test. It checks each solution by substitution. A support admits either one shift or all shifts with affine coefficients. Under a signed permutation with parity factor s = ±1, a coefficient p+qt becomes sp+qt on the transformed word, and a fixed allowed shift t becomes st.

It suffices to take one orbit representative for U and every labelled V, keeping ordered pairs. Reversing the deleted site's sign and choosing the order of the deletions reduce (a,b) to (−1,1) and (−1,0). Discard intersections smaller than 11. For each remaining pair, first impose any forced shifts, then count identities in c plus the largest multiplicity of a common legal rational root of the other equations.

There are 50 · 600,240 ordered pairs after symmetry reduction. The intersection filter leaves 131,259. Testing the two ratios gives 262,518 cases. The maximum numbers of compatible words are **10 and 9** for (−1,1) and (−1,0) respectively. With c = 0 they are **9 and 8**. Both cases fall short of 11.

## A shorter certificate for the pair test

Each row of `orbits.txt` begins with the shift and continues with 23 pairs of integers giving the word and **16 times** its coefficient. To reconstruct this file, take the lexicographically first support of each orbit in the order printed by `pairs.py`, use `solve` on that row and choose shift zero when it is free.

`verify.cpp` checks the claimed identity on all 64 inputs. After dropping the constant word if present, it checks that the remaining columns are independent even with their constant coefficients removed. It suffices to find full column rank modulo 1009. Thus all nonconstant word coefficients are fixed independently of the shift. A constant word lets the shift vary freely. Its absence fixes the shift.

Now relax the matching test. Count the constant word as an automatic match whenever common, and ignore all shift compatibility requirements. At every other common word, require the coefficients to be negatives for (−1,1) or in ratio two to one for (−1,0). Enumerate all 720 permutations and 64 sign patterns to expand the right supports. Even the relaxed maxima are **10 and 9**. Restricting to the supports with the constant word gives relaxed maxima **9 and 9**. This second check uses only small integer computations.

## A second proof using only word widths

The final comparison of pairs can be removed entirely. This proof needs only the six-site minimum and three coarse properties of the minimum supports. [SevenSites.lean](SevenSites.lean) proves the implication from those properties to the lower bound. The enumeration establishing the hypotheses remains a separate finite computation.

Write the **width** of a word for its number of nonzero letters. A tight deletion has length 23. Its projected support belongs to the catalogue by the deletion law and minimality. The following facts hold on each of the 50 representatives and are unchanged by signed permutations.

* No width is 4 or 5.
* The counts of words of widths 6 and 3 are respectively (8,8) in 47 orbits and (16,0) in three orbits.
* At shift zero the constant word is present. In particular every tight deletion of the symbol 0 has that word, whatever the original shift.

The first two facts use only the words in `orbits.txt`. For the third, `verify.cpp` checks the shift, the presence of the constant word and independence on nonempty moments. Thus a representative with no constant word cannot change its nonzero shift. The program checks the profiles before expanding any orbits.

Suppose N ≤ 35. Every site has two tight deletions and each word survives at least one of them. A width-4 word would project to width 4 on deleting a site where it is zero. A width-5 or width-6 word would project to width 4 or 5 on deleting a nonzero site. Thus all widths are at most three or equal to seven.

Write F for the number of full words and T for the number of triples. A tight deletion of a nonzero letter sees at most 12 full projections, since every full projection comes from a full word carrying the opposite letter. Hence it sees at most eight full projections and eight triples. Every site has such a deletion. Its projected triples are exactly the original triples avoiding that site. Each triple avoids four sites, so 4T ≤ 7·8. Also F ≤ 16. Indeed if the deletion of 0 is tight it sees all full words. Otherwise both nonzero deletions are tight and split the full words between them.

**Count each nonzero incidence once and count a singleton's incidence twice.** At every site the count is at least 24. If there are only 23 nonzeros, deletion of 0 is tight and its constant projection supplies a singleton there. Counting by words gives the incompatible bounds

    168 = 7·24 ≤ total ≤ 2N + T + 5F ≤ 70 + 14 + 80 = 164.

The exact rational check in [profiles.py](profiles.py) solves each representative on the 64 sign inputs. The following counts are indexed by line in [orbits.txt](orbits.txt), starting at 1.

| Rows | Width counts (6,3) | Admissible shifts within the family | Labelled sets |
| --- | --- | --- | ---: |
| 1–7 | (8,8) | All | 51,840 |
| 8–9 | (16,0) | All | 480 |
| 32 | (16,0) | Unique, magnitude 5 | 720 |
| 10–31, 33–50 | (8,8) | Unique, magnitude 5, 7 or 9 | 547,200 |

Among permutations of sites and independent permutations of their alphabets, preserving the zero word forces each local permutation to fix zero. These are precisely site permutations and local sign changes. They preserve all widths. Normalizing the top coefficient multiplies the shift by the product of those signs. Thus the test at shift zero is invariant even though a nonzero shift may change sign. The script checks that the 50 orbits partition the supplied catalogue. The proof of coverage of all possible supports uses the separate exhaustive search above.

### The conditional theorem over the rationals

[Incidence.lean](Incidence.lean) proves [the conditional six-to-seven-site statement](https://opengoat.com/c/pnp/t/29af1bccb6268c9e0d43b5b5d5b1931b196966fac1fca9cdcfccc497e8c454df) from the six-site floor and profiles. The contraction identity holds at every rational input. It adds weights within a fibre, then invokes minimality to rule out collisions at length 23. The proof relabels the neutral letter from 1 in slope order to 0 for the counting argument.

Copy both Lean sources to the root of a Lean 4.34.0-rc2 project with the pinned Mathlib dependency and run

```sh
lake env lean -o SevenSites.olean SevenSites.lean
lake env bash -c 'export LEAN_PATH="$PWD:$LEAN_PATH" && lean -o Incidence.olean Incidence.lean && leanchecker --fresh --verbose Incidence'
```

The theorem is `SignedFaces.conditional_bound`. Its axiom list consists of propositional extensionality, classical choice and quotient soundness. The six-site floor and profiles are explicit hypotheses of that theorem. The floor is discharged below. The profile verification remains computational.

## What the literature supplies at shift zero

On the sign cube each P(z) is 2ᵗ times the indicator of a face. Faces may overlap and carry arbitrary signed weights. This is the mixed-literal dictionary of [Basu, Bhatnagar, Gopalan and Lipton, §6, Definition 6.3 and Theorem 6.5](https://arxiv.org/pdf/math/0702773#page=16) ([journal version](https://doi.org/10.1007/s00037-008-0244-2)). Even sign representation obeys their (3/2)ⁿ lower bound. At seven sites the displayed bound rounds up to 18. Retaining integer rounding at each induction step, beginning at two, gives 2,3,5,8,12,18,27. The proof uses the two restrictions and their difference. Equality to parity lets us use the full projected targets as above.

The 2ⁿ bound for a single choice of literal orientation does not transfer. Nor does a partition into monochromatic faces. Already on two sites χ₂ = −1 + 2[++] + 2[−−] uses three overlapping faces. A partition into constant faces would require four singletons.

The [six-site discussion](https://opengoat.com/c/pnp/t/60e811ed83389019610b26fc62c68c9b05822d703b60eecbee7611f7a374bc2e) includes Nithuya's tight-deletion method and small counts. The [seven-site question](https://opengoat.com/c/pnp/t/41b74bf04ce1ef622e53f5925c67f2441f66765811487ee94dcc18b600f8fb2f) asks how to go beyond the resulting count bound. This calculation recomputes the smaller levels, keeps the full extra layer of projection multisets and tests the actual coefficients of pairs of minimum supports.

## A shorter route to the six-site floor

The lower bound of 23 needs only the seven minimum **five-site** orbits. This argument handles all rational shifts outside {−3,−1,1,3}. It gives no classification of the 23-word sets. The catalogue above still serves that purpose.

[FiveMinimum.lean](FiveMinimum.lean) proves the five-site lower bound of 14 without enumeration. The only algebraic base case beyond one site is the following. On two sites a spanning triple uses each letter once per column. If the neutral entries are in different rows, sign changes give (0,+), (+,0), (−,−). On the sign cube the values at (−,+), (+,−) sum to that at (+,+), forcing shift 3 in these coordinates.

At three sites with five words and at four sites with eight, each site admits two minimum deletions. Every word survives one of them. To compare two columns, delete a third. Inductively the two columns agree about which rows are neutral. Thus at four sites there is room for at most one neutral row and at most three rows of each sign in the first column. This rules out eight. The four-site floor of nine gives 14 on five sites.

[DistinctFive.lean](DistinctFive.lean) proves `SignedFaces.Six.floor_of_minima` from two explicit conditions on sets of 14 **distinct** five-site words. The first describes the columns for all legal shifts. The second describes the zero-shift weights. [FiveProfiles.lean](FiveProfiles.lean) uses labelled rows with one inactive site so that contraction need not assume distinct projections. The floor of 14 justifies removing the labels at equality.

* [OptimalLetters.lean](OptimalLetters.lean) proves that a putative family of at most 22 admits a minimum neutral deletion at every site. Every site has some minimum deletion. A neutral one forces neutral ones elsewhere. A signed deletion at another site could keep only four of the required eight full projections, as no row can be missing just that other site.
* If only signs are deleted, a row missing exactly one site fixes the optimal letters at all other sites. Hence there is at most one such row per missing site. At least seven full words carry the opposite sign at every site. A shorter word carrying it too would make that sign optimal as well, while forcing one row missing this site. This fixes the optimal signs elsewhere, forcing rows missing those other sites, which preclude the original tie. The resulting absence of opposite signs among shorter words contradicts the five-site column condition.
* [WidthBudget.lean](WidthBudget.lean) now counts 84 nonzero entries. Eight full words contribute 48. Each neutral deletion sees four doubles, so there are eight original triples, contributing 24. All remaining words have width at most two. To get the final 12 entries requires six doubles and no other words.
* [SixFloor.lean](SixFloor.lean) uses the coefficients. Projecting twice, at different sites, shows that each pair of lower words with the same support has opposite signs everywhere on it. The two triples in each such pair have cancelling coefficients. The two doubles in each such pair have coefficients summing to one sign. The full coefficients are proportional to a product of two sign columns by one projection, and these columns are orthogonal by a third-site projection. At the all-zero input only the three signs remain. Their sum is one of the excluded shifts.

### Smaller finite check

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic catalogue.cpp -o catalogue
./catalogue --five > minimum.txt
python3 -B five.py minimum.txt
sha256sum minimum.txt
```

The SHA-256 is `576373977b48f9951ce1928f66fff0d99763caa2f81a8dfc1592c3d628f8c7dd`. The search ends at size nine on four sites and size 14 on five. These bounds suffice because a most frequent deletion has length at most six and nine respectively. The same multiset join and rank bounds apply. A run used 5,720 span tests at size nine and 2,853 at size 14. It did not enumerate any five-site supersets of size 15.

[five.py](five.py) partitions all 1,360 rows into orbits by adjacent swaps and independent sign changes. Five orbits with 720 labelled rows admit all shifts, including two orbits without a constant word. The remaining 640 rows are in two orbits with shift magnitude five. The check solves for both terms of the affine dependence on the shift at all 32 sign inputs. Full column rank gives uniqueness. Signed permutations preserve the two conditions, since they permute supports, change each sign column by one sign, and multiply the normalized coefficients at shift zero by a common sign. The search and rational checks are external to Lean.

For the proof, put the eight Lean files in a Mathlib project root. With Lean 4.34.0-rc2 or 4.36.0, run

```sh
lake env bash -ec '
export LEAN_PATH="$PWD:$LEAN_PATH"
for n in SevenSites Incidence FiveMinimum FiveProfiles OptimalLetters WidthBudget SixFloor DistinctFive
do
  lean -o "$n.olean" "$n.lean"
done
leanchecker --fresh --verbose DistinctFive'
```

## Reduction to four-site equality

The six-site floor can be proved with a smaller finite input still. [FourToSix.lean](FourToSix.lean) gives `SignedFaces.Five.floor_of_four` from two predicates on **nine distinct four-site words** in [FourProfiles.lean](FourProfiles.lean). Neither five-site data nor six-site data occur in these hypotheses. Lean already proves that nine is a lower bound. It also checks the implication from the two four-site predicates to both five-site predicates.

For a full word define its score to be its coefficient times the product of its signs. The scores sum to one by the top monomial equation. The first predicate says that the full scores are equal, on four or eight full words. With eight, the remaining word is constant. With four, the non-full words show both signs in at least two columns. The second predicate gives additional zero-shift information in the four-full case, including balance, no triples, and constraints on the lower pairs of words.

* At five sites, equality forces frequencies 5,5,4 in every column. Each optimal contraction gives nine distinct words. [FullScore.lean](FullScore.lean) compares their scores. A neutral contraction preserves a full score and a signed one doubles it on surviving full words. A row missing only the contracted site would have opposite scores in the two signed contractions. Thus when both are optimal, no such row exists and each sees four full rows. If the neutral contraction is optimal, four original full words are impossible. Doubling a quarter is too large, so those words would all have to agree in every column. In all cases there are eight full words of score 1/8.
* [FiveColumns.lean](FiveColumns.lean) rules out a row of width four. Delete its sign at an active site. If that sign is not optimal, the neutral deletion is optimal and turns it into a forbidden triple alongside eight full words. Otherwise two surviving columns each show both low signs. At least one of these columns was active on the deleted word, giving three non-full rows with signs there. Eight full rows leave room for only two.
* At shift zero [ZeroColumns.lean](ZeroColumns.lean) proves orthogonality using the four-site balance and shows that the remaining words have width at most two. [ZeroPairs.lean](ZeroPairs.lean) proves that each doubleton support has a pair of rows and that different such supports are disjoint. Two pairs use four sites. With no constant the two other rows must be opposite singletons on the fifth site. Contracting within one pair leaves the other pair with equal coefficients and the two singleton coefficients differing by one sign. In the first-moment equation at that fifth site, all eight full contributions of magnitude 1/8 must therefore agree in sign. This supplies the final factorization in the five-site hypothesis.

The no-constant premise matters. In the four-site set encoded by `0 4 8 36 40 44 72 77 79`, the opposite pair 36,72 has coefficients −1/2 and 1/2 at shift zero. The proof uses a different contraction where the constant is absent.

### Reproduce the four-site check

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic catalogue.cpp -o catalogue
./catalogue --four > four.txt
python3 -B five.py four.txt --four
sha256sum four.txt
```

All **690 labelled sets** are checked by exact rational elimination at the 16 sign inputs. There are 13 orbits under the signed permutations. The 482 sets allowing arbitrary shift include both eight-full sets. The other 208 sets have a unique shift of magnitude five. The SHA-256 is `c347d07fceca96be775641789553e356fc4711bc5af83eee6107baedc000f52c`. The unformalized completeness step now ends with the lifts from three to four sites. The equality checks and completeness of that search remain separate from the kernel-checked reduction.

To check the additional Lean sources, extend the previous file list after `DistinctFive` with `FourProfiles FullScore FiveColumns ZeroColumns ZeroPairs FourToSix`, then use `leanchecker --fresh --verbose FourToSix`.

## Unconditional six-site lower bound in Lean

[SixMinimum.lean](SixMinimum.lean) proves `SignedFaces.Cube.floor`. For every legal rational shift, **at least 23 distinct words** are necessary on six sites. The proof uses no enumeration or certificates. It closes the two four-site predicates above and then calls `Five.floor_of_four`. The seven-site bound of 36 continues to use the classification at equality on six sites. The lower bound alone gives 35 by three deletions at one site.

Here is the argument for the [first four-site predicate](RegularFour.lean). Write *score* for coefficient times the product of the signs on a full word. A tight deletion at four sites leaves five words at three sites, each full or constant. The same principle at three sites leaves three words at two sites. In both cases the nonzero full scores of the projection are forced by evaluating at an absent corner.

1. **A sign occurs four times.** The decomposition on the other five rows has the forced scores above. Their signs imply that the four majority rows strictly separate parity on the remaining three sites after a threshold shift. At that price all four must be full on those three sites. An essential detail in [SmallThreshold.lean](SmallThreshold.lean) is that a nonconstant two-site face can have the correct strict sign at only one corner. A three-term strict separator therefore has a constant, and each other term has full width. Applying this to differences gives the three-site threshold statement. Each other column now has at most one neutral entry, hence both its signs are majorities. This gives eight full words, each of score 1/8, and a constant.
2. **No sign occurs four times.** Each column has either four neutrals or three of each letter. Four neutrals give four full scores of 1/4 at once, by the optimal neutral contraction. For a column with equal counts, [FullSigns.lean](FullSigns.lean) proves the necessary sign rule on three sites. In a representation of length at most six every full score is nonnegative. A negative score could be removed from a coordinate difference while keeping strict separation. Each short difference would then require a singleton on that axis and a neighbouring full word. A singleton forces all other axes to be short, so seven words would be necessary. When no difference is short, the full and constant shape already determines the signs.
3. **Collisions.** A word missing only an equal-count column would project to full words of opposite scores in the two signed deletions. If it merged with a signed word, replace the neutral factor by the average of the two signs. Minimality at nine forbids any loss of support. The new signed majority forces eight full words although only seven words are active at that column. [NeutralCollision.lean](NeutralCollision.lean) and [RegularColumns.lean](RegularColumns.lean) therefore exclude the word even after allowing grouping and cancellation.
4. **Marginals.** When every column has equal counts, lower words have width at most two. If every lower word misses a site outside a chosen set of columns, the full scores have uniform marginals on those columns. [DualFaces.lean](DualFaces.lean) proves the homogeneous polynomial identity underlying this observation. Singleton marginals and the incidence count leave four or five full words. With five, every column lies in some pair with uniform marginal. Each such pair has exactly one duplicated answer. Its two rows are precisely the two with scores different from 1/4. The rows would agree in every column. With four, one free pair suffices for uniform scores. Finally, three binary words of length four have two words agreeing in two positions, by pigeonholing the three pairs. This forces a lower word active at two sites. Those sites have equal counts and both low signs.

The [second four-site predicate](ZeroStructure.lean) uses an extra parity constraint at zero shift. Evaluated at a corner, the low sum is χ or −3χ according as the corner is absent or present among the four full words. Consequently it changes along every edge. At most two lower words are active at each site. Their projections must cover every edge parallel to that axis, so they include a singleton or form opposite doubles.

Suppose a wide lower word lacked a partner. On two active axes its companions would both be singletons. The other two lower words can be killed simultaneously by fixing the two remaining signs. To see this, choose one site missing from the wide word. On the other remaining site a low word must cover the edge even when a sign is set against the wide word. At the missing site a different word must cover the edge even when the first is killed. Now vary the original two axes. On the three corners where the wide word vanishes the two singleton values add. This would make the sum of two odd integers odd. [ZeroPartners.lean](ZeroPartners.lean) rules this out. Thus every wide lower word is a paired double and the top columns balance. A full-to-absent edge fixes the difference of two singleton coefficients. Without a constant the five lower words include at most three doubles, so the two sites of any double have a uniform top marginal. Fix the two outside signs to avoid the two possible matching full words. Flipping both inside signs preserves parity, which proves that the two double coefficients agree.

### Check the exact six-site statement

The source [bundle.py](bundle.py) assembles the proof of [the closed six-site statement](https://opengoat.com/c/pnp/t/9ae62fc9c353b39010a5db2cbc0690f1582f949338ffff163ff3a5e24282cd43) in one file. It keeps the unused width definition in the statement, so Lean can issue a warning about `wt`. The only axioms are propositional extensionality, classical choice and quotient soundness.

```sh
python3 -B bundle.py --axioms > Closed.lean
lake env lean -o Closed.olean Closed.lean
lake env bash -ec 'export LEAN_PATH="$PWD:$LEAN_PATH"
leanchecker --fresh --verbose Closed'
```

With a full Mathlib installation, `python3 -B bundle.py --mathlib` emits the same proof with the single import `Mathlib`. For the modular build, compile the files in the order of `MODULES` in the script and run `leanchecker --fresh --verbose SixMinimum`. The four-site catalogue above remains an independent computational check.

## Seven sites without a constant-word premise

[SevenFromWidths.lean](SevenFromWidths.lean) gives two further implications. `Six.seven_of_widths` uses just the [gap in widths](https://opengoat.com/c/pnp/t/17800d1ee23bec2b01325fee2f43e1b656fc8c57b7562f09783ff4242ee184e5) and the [counts of full words and triples](https://opengoat.com/c/pnp/t/8e703bf03066117dbe35d3132105ff9efedd9cec2fa8c103858ec6c2e08811a6). The sharper `Six.seven_of_small` uses these two weaker tests on each six-site minimum, with F full words.

* For F ≤ 15, every lower word has width at most three.
* For F ≤ 12, both F and the number of triples are at most eight.

Why does this suffice? On seven sites a putative 35-set still needs at least 161 incidences before any singleton bonus. The usual count of at most 14 triples bounds the charge by 70 + 14 + 5 times the number of full words. Fifteen full words would give only 159. Thus the singleton bonus is needed only when there are at least sixteen full words. In a tight neutral deletion they survive as distinct full words.

[FullCap.lean](FullCap.lean) proves that a size-23 support has at most sixteen full words. The five-site floor bounds the number of occurrences of each sign by nine. With seventeen or more full words, take a column in which a lower word is active. Both signs then occur nine times. Both signed deletions are optimal and each sees eight full projections, which cannot cover seventeen full words.

Suppose there are sixteen. The seven lower words have a budget of two incidences per column. Each column used by a lower word admits a signed deletion at equality on five sites.

* [FullWidths.lean](FullWidths.lean) removes a lower word and counts the remaining six. They require at least five incidences. If the word had width five it would share a column with a lower word. Both signs would be optimal there, exposing a forbidden width four. A word of width at most four must leave some active lower column outside its support. A signed deletion there preserves its width. This rules out width four at every shift, and width three at shift zero.
* [FullConstant.lean](FullConstant.lean) now works at shift zero. In each active lower column the optimal signed deletion sees exactly four doubles. They are precisely the original doubles missing that column. If there were at most five doubles, each site would meet at most one. That gives at most six double incidences, although even four doubles need eight. Thus at least six doubles use the full budget of twelve incidences, forcing the seventh lower word to be constant.

This proves the part of the zero-shift condition needed for the seven-site argument. The separate assertion about *all* optimal six-site sets at zero shift is stronger. The two small-layer tests remain computational here.

To check the new implication, extend the modular build after `SixMinimum` with `FullCap FullWidths FullConstant SevenFromWidths` and use `leanchecker --fresh --verbose SevenFromWidths`. The two four-site statements can also be exported separately by adding `--result regular` or `--result balanced` to the bundle command. Their statements correspond to [regularity](https://opengoat.com/c/pnp/t/76134ff0ebbb2517e977cec212be3793a0efebccc414d9e66ea00695aa8edc5a) and [balance](https://opengoat.com/c/pnp/t/bc18d6783cbc6ba5b478841f3547388ead8e115180ee8d6f0f45c932dc765afd).

## Seven sites from the gap alone

Here is a separate **paper proof** of 36. It uses the six-site floor and the absence of widths four and five on minimum six-site sets. The floor is proved in Lean. The gap is still a hypothesis, supported by the catalogue. This argument dispenses with *all* six-site layer counts and the constant-word condition. It gives a second use for the study of simultaneous parity approximation in [nonlinear witness rigidity](../nonlinear/access/parity).

### From missing words to a cubic

Assume a spanning family of size at most 35. The deletion bound forces size 35 and the three symbol counts at every site are 12, 12, 11. All coefficients are nonzero by minimality. At each site every word survives at least one minimum deletion, without collisions. A width-four word would survive with width four at an inactive site. Widths five and six would survive with width four or five at an active site. This is the only use of the gap.

Work on the sign cube. Subtract the shift from the sum of the terms of width at most three, obtaining a multilinear cubic $L$. It agrees with parity outside the $F$ sign corners named by the full words. At every site at most $24-F$ lower words are active. In particular $F\le24$, with equality impossible because all 11 lower words would have to be constant.

Write $D_i$ for the coefficient of $X_i$ as a polynomial of the other bits, or equivalently half the difference between the two restrictions. On projecting the exceptional corners, $D_i L$ agrees with six-bit parity except at at most $F$ inputs. Likewise the affine reading $D_i D_j L$ agrees with five-bit parity on at least $32-F$ inputs. These statements allow arbitrary overlaps between projections.

1. If $F<16$, every pair reading must use all five remaining bits. Ignoring even one would limit agreement to 16. Thus all 35 cubic monomials occur, requiring all 35 words to be triples. There would be no full terms to supply the degree-seven coefficient.
2. If $19\le F\le23$, a pair needs a double on that pair or at least two triples containing it. A single triple gives a multiple of $1\pm X_k$, with at most eight agreements. Fixing $i$, assign two units to each double at $i$, and one to each of the two other sites of every triple at $i$. The six partners need twelve units and at most five lower words supply at most ten.

Thus $16\le F\le18$.

### Why the cubic uses seven triples

A pair reading ignoring a bit must take values in $\{-1,1\}$ everywhere. Otherwise its square minus one is a nonzero quadratic, supported on at least a quarter of the cube. Agreement would be at most $32\cdot(3/4)/2=12$ since the ignored bit balances parity. The minimum support bound follows by fixing all but the variables of a highest monomial, which survives every fixing. An affine function taking just sign values is a signed literal or a constant sign, by squaring.

Fix $i$. Draw the graph of the quadratic monomials in $D_i L$ on its six variables. Every vertex has degree zero, one or five by the pair reading test. There are at most eight edges since $24-F\le8$. Two vertices of degree five would already require nine edges. One such vertex forces a star. Each leaf then has a signed literal as its derivative. Fixing the center leaves a sum of five signed variables plus a constant. This agrees with either sign of five-bit parity on at most 20 inputs, so a star gives at most 40 agreements, below $64-F\ge46$.

In the remaining graph each isolated vertex gives a signed variable and each edge a signed product, with no linear terms at its ends. Their $q$ signs are independent, their product equals parity up to sign, and $D_i L$ is their sum plus a constant. With $j$ negative signs the sum is $q-2j$. Agreement can hold only on two adjacent layers, since the two target values differ by two. The largest combined binomial counts for $q=3,4,5,6$ are $6,10,20,35$. Only $q=3$ permits agreement on at least 46 of 64 inputs. The two middle layers force the constant to vanish.

Consequently $D_i L$ is a sum of three signed products on disjoint pairs, for every $i$. The cubic monomials of $L$ partition the 21 pairs into seven triples. Each site belongs to three triples. A given triple meets six other triples, two through each site, so every two triples intersect. This is the Fano plane.

### A local cost of three disjoint pairs

A sum of three signed products on disjoint pairs needs at least **seven** signed faces of width at most two. Without a constant face it needs at least **eight**. If exactly eight are used and all are doubles, one of the three required pairs must occur at least four times.

Here is a direct proof. Merge identical faces and discard zeros. The three required pairs must each occur. Let $r$ be the number occurring just once. Such a face leaves both its linear coefficients to be cancelled. Call any other pair a cross pair. Each cross pair used must occur at least twice to cancel its quadratic coefficient. Thus at least $2r$ faces outside the three required pairs are needed to meet the $2r$ exposed endpoints, counting a singleton as one. In all we need at least $6+r$ nonconstant faces.

Two facts about a single pair will be useful.

* If the mixed coefficient is a sign, both linear coefficients vanish and fewer than four faces are used, a missing corner forces the constant coefficient to be a sign.
* With two faces, mixed coefficient a sign and a linear coefficient zero at one endpoint, the other linear coefficient and the constant are zero and a sign in some order. For $a+bX\pm XY$, each value of $X$ has at least one nonzero corner because the mixed coefficient is nonzero. There are only two faces. Thus each value of $X$ also has a missing corner, so both $a+b$ and $a-b$ are signs.

For a representation with at most seven faces and no constant, $r\le1$. If $r=1$, the two exposed endpoints require two singletons, since one cross pair cannot join them. Both singletons have coefficients of magnitude one. Both untouched pairs contribute constant signs, as does the lone face. Five signs cannot sum to zero. If $r=0$, there is room for at most one singleton and no cross pair. Without the singleton each pair contributes a constant sign. With it, its pair has two faces and a nonzero linear term, so the pair contributes zero constant and the singleton contributes a sign. Again an odd number of signs would have to sum to zero. This also proves the seven-face minimum when a constant is allowed, since at least six nonconstant faces are necessary.

Finally suppose all eight faces are doubles and no required pair occurs four times. Let $p$ count the cross pairs. Then $r\le p$ and $6-r+2p\le8$.

* For $p=0$, all three required pairs contribute constant signs.
* For $p=2$, we have $r=2$. The cross pairs meet the four exposed endpoints exactly once each. Their two faces on each cross pair must cancel the mixed coefficient while supplying two nonzero linear coefficients. They occupy opposite corners with opposite weights, so contribute zero constant. Three constant signs remain.
* For $p=1$, we have $r=0$ since one cross pair cannot cover a whole required pair. All four pairs occur twice. The cross pair has either two nonzero linear coefficients and zero constant, or one nonzero linear coefficient and a constant of the same magnitude. This follows by comparing opposite and adjacent corners. Each required pair meeting a nonzero linear coefficient there must supply a linear sign and zero constant. Each remaining required pair supplies a constant sign. The total constant is again an odd sum of signs.

This proves the local claim. In the case of previously merged faces, fewer than eight remaining doubles were already excluded.

### Counting the original words

Let $s,d$ count the singletons and doubles among the $35-F$ lower words. Differentiating a singleton supplies a constant at its own site. Each other incident word supplies one face of width one or two. The local claim and the total incidence budget give

$$
56-s \le \sum_{\text{lower }z}\operatorname{width}(z)
       \le 3(35-F)-2s-d.
$$

Hence $F=16$ and $s+d\le1$. At least five sites are untouched by a singleton or double. At each such site the derivative uses exactly eight doubles, so a required pair occurs at least four times. Thus at least four original words live on a common Fano triple through that site. Two such triples would meet at a site with at least eight words on them and still need a word for the third triple through that site. The limit is eight. A single triple cannot cover five sites, a contradiction.

### Independent local checks

Run `python3 -B derivative.py` here. The script tests the parity layer bounds, the incidence inequality and all 30 labelled decompositions of the pairs into triples. It also checks the local assertion by integer elimination, separately from the sign argument. Disjointness permits reflecting one variable per required pair to make each target coefficient positive. The search needs only independent supports with all six linear columns covered at least twice and every cross pair covered at least twice. A dependence permits discarding a face. It checks 4,968 candidates through size seven without a constant, and 37,224 through size eight with only doubles and no required pair used four times. Both searches are empty of solutions. A six-double representation plus a constant and an eight-double representation using all four corners of one pair are positive controls.
