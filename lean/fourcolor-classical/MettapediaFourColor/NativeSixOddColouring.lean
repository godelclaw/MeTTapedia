import MettapediaFourColor.NativeSixOddCaps
import MettapediaFourColor.NativeContinuationFrontier

/-!
# A closed native colouring induction with six odd vertices outside the core

The frame is intrinsic: actual spherical geometry, noncore upper degree
six, remote lower degree five, at most six odd noncore vertices and a low
core neighbour. Every recursive child retains this same frame and has
strictly fewer actual darts. If no four-star or paid ear is present, Euler
and cyclic packing supply two ears with one shared six-valent connector.
No source-colouring or native-colouring induction hypothesis remains in
the final theorem.
-/
namespace FourColor.NativeSixOdd
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere
open NativeThreeFringeSupply NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) {limit : ℕ}

theorem normalized_colour {W F : Type} [Fintype W] [DecidableEq W]
    [Fintype F] [DecidableEq F] (S : RotationSystem.{0, 0, 0} W F) (core : W)
    (geometry : Geometry S)
    (upper : ∀ v, v ≠ core → degree S v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph S).Adj core v → 5 ≤ degree S v)
    (odd : (NativeCoreParity.oddOutside S core).card ≤ limit)
    (low : ∃ v, (rotationPrimalGraph S).Adj core v ∧ degree S v ≤ 4)
    (strict : Nat.card S.D < Nat.card R.D) (smaller : Smaller R limit) (ceiling : limit ≤ 12) :
    (rotationPrimalGraph S).Colorable 4 := by
  rcases NativeBoundedNormalization.normalize S core geometry upper remote limit ceiling odd low
      with solved | pending
  · exact solved
  · obtain ⟨B, bound⟩ := pending
    have size : Nat.card B.map.D ≤ Nat.card S.D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S B
    have colour := smaller B.map B.core B.geometry B.minimum B.upper B.remote bound B.low
      (size.trans_lt strict)
    obtain ⟨full, _⟩ := B.reconstruct colour.some
    exact ⟨full⟩

section Four
open EulerianFourStar
variable (d : R.D) (geometry : Geometry R) (four : degree R (R.vertOf d) = 4)
  (minimum : ∀ v, 3 ≤ degree R v)
  (upper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
  (remote : ∀ v, v ≠ neighbour R d 0 →
    ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ limit)
  (smaller : Smaller R limit) (ceiling : limit ≤ 12)

include geometry four minimum upper remote odd smaller ceiling in
theorem four_legal (legal : LegalPair R d) : (rotationPrimalGraph R).Colorable 4 := by
  let S := reduced R d geometry four minimum legal
  let C := vertexLabel R d legal (neighbour R d 0)
  have strict : Nat.card S.D < Nat.card R.D := by
    simpa only [Nat.card_eq_fintype_card] using
      reduced_strict_darts R d geometry four minimum legal
  have colour := normalized_colour R S C (sphere_reduced R d geometry four minimum legal)
    (NativeCoreFourUpper.upper R d geometry four minimum legal upper)
    (NativeCoreFourFold.remote_minimum R d geometry four minimum legal remote)
    ((NativeCoreParity.four_budget R d geometry four minimum legal).trans odd)
    (NativeCoreFourUpper.supplied_low R d geometry four minimum legal upper) strict smaller ceiling
  obtain ⟨full, _⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum legal colour.some
  exact ⟨full⟩

include geometry four minimum upper remote odd smaller ceiling in
theorem four_supplied : (rotationPrimalGraph R).Colorable 4 := by
  by_cases repeated : neighbour R d 0 = neighbour R d 2
  · let a := reverse R d 0
    let b := reverse R d 2
    have source : R.vertOf a = R.vertOf b := repeated
    have target : R.vertOf (R.alpha a) = R.vertOf (R.alpha b) := by
      simp only [a, b, reverse, R.alpha_involutive, spoke_source]
    have different : R.edgeOf a ≠ R.edgeOf b := by
      intro same
      have edges : R.edgeOf (spoke R d 0) = R.edgeOf (spoke R d 2) := by
        simpa only [a, b, reverse, R.edge_alpha] using same
      exact (by decide : (0 : Fin 4) ≠ 2)
        (NativeRepeatedCoreSplit.spoke_edge_injective R d geometry four edges)
    obtain ⟨side, cut⟩ := NativeParallelFaceCut.exists_cut R geometry a b source target different
    exact parallel_supplied R a b source target geometry side cut different upper remote odd smaller
      ceiling
  · by_cases chord : (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 2)
    · obtain ⟨edge, source, target⟩ := chord
      exact triangle_supplied R d geometry four edge source target upper remote odd smaller ceiling
    · exact four_legal R d geometry four minimum upper remote odd smaller ceiling ⟨repeated, chord⟩

end Four

section Three
open NativeThreeStar
variable (core : V) (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
  (upper : ∀ v, v ≠ core → degree R v ≤ 6)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R core).card ≤ limit)
  (smaller : Smaller R limit) (ceiling : limit ≤ 12)

include geometry minimum upper remote odd smaller ceiling in
theorem paid_supplied (ear : NativeTwelveOddSupply.PaidEar R core) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨d, three, atCore, result⟩ := NativeTwelveOddReduction.paid R core geometry minimum
    upper remote (odd.trans ceiling) ear
  dsimp only at result
  obtain ⟨sphere, drop, _, higher, lower, _, count, _, low, restore⟩ := result
  let S := NativeThreeStar.reduced R d geometry three
  let C := NativeThreeStar.project R d geometry three core
  change (NativeCoreParity.oddOutside S C).card + 1 ≤
    (NativeCoreParity.oddOutside R core).card at count
  change Fintype.card S.D + 6 = Fintype.card R.D at drop
  have bound : (NativeCoreParity.oddOutside S C).card ≤ limit := by omega
  have strict : Nat.card S.D < Nat.card R.D := by
    simp only [Nat.card_eq_fintype_card]
    omega
  have colour := normalized_colour R S C sphere higher lower bound low strict smaller ceiling
  obtain ⟨full, _⟩ := restore colour.some
  exact ⟨full⟩

include geometry minimum upper remote odd smaller ceiling in
theorem isolated_supplied
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (pressure : (NativeCoreParity.oddOutside R core).card < (threes R core).card + 6) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨d, source, first, second, different, six⟩ :=
    NativeJointEarSupply.supplied_pair R core geometry minimum degrees remote isolated pressure
  let a := R.alpha d
  let b := R.alpha (R.rho (R.rho d))
  have aThree : degree R (R.vertOf a) = 3 := first
  have bThree : degree R (R.vertOf b) = 3 := second
  have distinct : R.vertOf a ≠ R.vertOf b := different
  have common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a) := by
    simp only [a, b, R.alpha_involutive, R.vert_rho]
  have atCore : R.vertOf (R.alpha a) = core := by
    simpa only [a, R.alpha_involutive] using source
  have awayA : R.vertOf a ≠ core := by
    rw [← atCore]
    exact R.no_self_loops a
  have awayB : R.vertOf b ≠ core := by
    rw [← atCore, ← common]
    exact R.no_self_loops b
  have apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b) := by
    intro edge
    have even := isolated _ awayA aThree _ awayB edge
    omega
  let T := NativeTwoEarDeletion.reduced R a b geometry aThree bThree distinct common apart
  let K := NativeTwoEarDeletion.core R a b geometry aThree bThree distinct common apart
  let x := target R (R.rho d)
  have firstEdge : (rotationPrimalGraph R).Adj (R.vertOf a) x :=
    EulerianFourStar.consecutive_neighbour_edge R geometry d
  have secondEdge : (rotationPrimalGraph R).Adj (R.vertOf b) x :=
    (EulerianFourStar.consecutive_neighbour_edge R geometry (R.rho d)).symm
  have coreEdge : (rotationPrimalGraph R).Adj (R.vertOf (R.alpha a)) x := by
    rw [atCore]
    exact ⟨R.rho d, (R.vert_rho d).trans source, rfl⟩
  have upper' : ∀ v, v ≠ R.vertOf (R.alpha a) → degree R v ≤ 6 := by
    simpa only [atCore] using upper
  have remote' : ∀ v, v ≠ R.vertOf (R.alpha a) →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf (R.alpha a)) v → 5 ≤ degree R v := by
    simpa only [atCore] using remote
  have odd' : (NativeCoreParity.oddOutside R (R.vertOf (R.alpha a))).card ≤ limit := by
    simpa only [atCore] using odd
  obtain ⟨higher, lower, _⟩ := NativeTwoEarDeletion.preserves R a b geometry aThree bThree
    distinct common apart upper' remote'
      (NativeTwelveOddReduction.remote_budget R _ (odd'.trans ceiling))
  have budget := (NativeTwoEarDeletion.odd_budget R a b geometry aThree bThree distinct common
    apart x six firstEdge secondEdge coreEdge).trans odd'
  obtain ⟨v, edge, four⟩ := NativeTwoEarDeletion.supplied_connector R a b geometry aThree bThree
    distinct common apart x six firstEdge secondEdge coreEdge
  have strict : Nat.card (T).D < Nat.card R.D := by
    have count := NativeTwoEarDeletion.dart_count R a b geometry aThree bThree distinct common apart
    change Fintype.card (T).D + 12 = Fintype.card R.D at count
    simp only [Nat.card_eq_fintype_card]
    omega
  have colour := normalized_colour R T K
    (NativeTwoEarDeletion.sphere R a b geometry aThree bThree distinct common apart)
    higher lower budget ⟨v, edge, le_of_eq four⟩ strict smaller ceiling
  obtain ⟨full, _⟩ := NativeTwoEarDeletion.reconstruct R a b geometry aThree bThree
    distinct common apart colour.some
  exact ⟨full⟩

end Three

theorem step (core : V) (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 6)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (smaller : Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  by_cases four : ∃ v, v ≠ core ∧ degree R v = 4
  · obtain ⟨v, away, four⟩ := four
    have near : (rotationPrimalGraph R).Adj core v := by
      by_contra far
      have lower := remote v away far
      omega
    obtain ⟨e, source, target⟩ := near
    let d := R.alpha e
    have atCore : EulerianFourStar.neighbour R d 0 = core := by
      change R.vertOf (R.alpha (R.alpha e)) = core
      simpa only [R.alpha_involutive] using source
    apply four_supplied R d geometry (by rw [target]; exact four) minimum
    · simpa only [atCore] using upper
    · simpa only [atCore] using remote
    · simpa only [atCore] using odd
    · exact smaller
    · decide
  · have noFour : ∀ v, v ≠ core → degree R v ≠ 4 :=
      fun v away equal => four ⟨v, away, equal⟩
    have degrees := NativeTwelveOddSupply.degrees R core minimum upper noFour
    rcases NativeTwelveOddSupply.paid_or_isolated R core geometry degrees remote with
      paid | isolated
    · exact paid_supplied R core geometry minimum upper remote odd smaller (by decide) paid
    · obtain ⟨v, edge, bound⟩ := low
      have away : v ≠ core := edge.ne.symm
      have three : degree R v = 3 := by
        have lower := minimum v
        have excluded := noFour v away
        omega
      have positive : 0 < (threes R core).card := Finset.card_pos.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, away, three⟩⟩
      exact isolated_supplied R core geometry minimum upper remote odd smaller (by decide)
        degrees isolated (by omega)

/-- The strict induction also accepts a supplied low neighbour. -/
theorem colourable_of_low (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 6)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) :
    (rotationPrimalGraph R).Colorable 4 := by
  generalize size : Nat.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | _ n ih =>
    rcases NativeBoundedNormalization.normalize R core geometry upper remote 6 (by decide) odd low
        with solved | pending
    · exact solved
    · obtain ⟨F, bound⟩ := pending
      have smaller : Smaller F.map := by
        intro W E _ _ _ _ S c sphere _ higher lower count fringe strict
        have below : Nat.card S.D < n := by
          have le : Nat.card F.map.D ≤ Nat.card R.D := by
            simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le R F
          omega
        exact ih (Nat.card S.D) below S c sphere higher lower count fringe rfl
      have colour := step F.map F.core F.geometry F.minimum F.upper F.remote bound F.low smaller
      obtain ⟨full, _⟩ := F.reconstruct colour.some
      exact ⟨full⟩

theorem low_supplied (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 7) :
    ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4 := by
  by_contra absent
  have lower (v : V) (away : v ≠ core) : 5 ≤ degree R v := by
    by_cases near : (rotationPrimalGraph R).Adj core v
    · by_contra small
      exact absent ⟨v, near, by omega⟩
    · exact remote v away near
  have degrees (v : V) (away : v ≠ core) :
      degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6 := by
    have high := upper v away
    have low := lower v away
    omega
  have noEars : (threes R core).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨away, three⟩ := (Finset.mem_filter.mp member).2
    have five := lower v away
    omega
  have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
  have positive := NativeTriangularMinimum.minimum_two R geometry core
  omega

/-- Every native sphere in the geometric six-odd domain has a complete colouring. -/
theorem colourable (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 6) :
    (rotationPrimalGraph R).Colorable 4 :=
  colourable_of_low R core geometry upper remote odd
    (low_supplied R core geometry upper remote (odd.trans (by decide)))

end
end FourColor.NativeSixOdd
