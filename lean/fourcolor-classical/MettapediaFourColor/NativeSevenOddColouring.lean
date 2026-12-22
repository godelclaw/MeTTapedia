import MettapediaFourColor.NativeSixOddColouring

/-!
# Seven odd vertices still admit a closed geometric native induction

The common budget-preserving cap, fold and ear laws are unchanged. The
one extra fringe has exactly one isolated ear and a three-valent core.
Their shared six-valent neighbour supplies a new marker. Deleting the
old core against the odd ear recovers the marker's one-slot cost, before
two-star cleanup. Every recursive child is strictly smaller in actual
darts and retains the seven-odd domain.
-/
namespace FourColor.NativeSevenOdd
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar
open NativeThreeFringeSupply NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

abbrev Smaller : Prop := NativeSixOdd.Smaller R 7

theorem single (core : V) (geometry : Geometry R)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (count : (threes R core).card = 1) (coreThree : degree R core = 3)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 7)
    (smaller : Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨u, earset⟩ := Finset.card_eq_one.mp count
  have member : u ∈ threes R core := by rw [earset]; simp
  obtain ⟨away, three⟩ := (Finset.mem_filter.mp member).2
  have unique (v : V) (different : v ≠ core) (three : degree R v = 3) : v = u := by
    have mem : v ∈ threes R core := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, different, three⟩
    rwa [earset, Finset.mem_singleton] at mem
  have minimum (v : V) : 3 ≤ degree R v := by
    by_cases same : v = core
    · rw [same, coreThree]
    · rcases degrees v same with h | h | h <;> omega
  have upper (v : V) : degree R v ≤ 6 := by
    by_cases same : v = core
    · rw [same, coreThree]; decide
    · rcases degrees v same with h | h | h <;> omega
  obtain ⟨a, source, label⟩ := NativeTightEarPacking.near R core remote u away three
  have marked : a ∈ NativeThreeFringeSupply.marked R core := Finset.mem_filter.mpr
    ⟨by simp [RotationSystem.dartsAt, source], by rwa [label]⟩
  let e := R.rho a
  let next := target R e
  have nextSix : degree R next = 6 := next_six R core geometry isolated a marked
  have coreEdge : (rotationPrimalGraph R).Adj core next :=
    ⟨e, (R.vert_rho a).trans source, rfl⟩
  have earEdge : (rotationPrimalGraph R).Adj u next := by
    have edge := EulerianFourStar.consecutive_neighbour_edge R geometry a
    simpa only [next, e, target, label] using edge
  have lower : ∀ v, v ≠ next → ¬ (rotationPrimalGraph R).Adj next v → 5 ≤ degree R v := by
    intro v _ far
    by_cases same : v = core
    · exact (far (same ▸ coreEdge.symm)).elim
    · rcases degrees v same with h | h | h
      · exact (far (unique v same h ▸ earEdge.symm)).elim
      · omega
      · omega
  have rebased := NativeMarkerBudget.change R core next
  have budget : (NativeCoreParity.oddOutside R next).card ≤ 12 := by omega
  have nativeThree : degree R (R.vertOf e) = 3 := by
    rw [R.vert_rho, source]
    exact coreThree
  have neighbourZero : neighbour R e 0 = next := rfl
  obtain ⟨i, same⟩ := NativeThreeStar.hub_dart R e geometry nativeThree a
    (source.trans ((R.vert_rho a).trans source).symm)
  have value : neighbour R e i = u :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans label
  have notZero : i ≠ 0 := by
    intro zero
    have bad : degree R u = 6 := by rw [← value, zero, neighbourZero]; exact nextSix
    omega
  obtain ⟨d, paidThree, atMarker, result⟩ := NativeTwelveOddReduction.paid R next geometry
    minimum (fun v _ => upper v) lower budget
      ⟨e, nativeThree, neighbourZero, i, notZero, by rw [value, three]; decide⟩
  dsimp only at result
  obtain ⟨sphere, drop, _, higher, remote', _, paid, _, low, restore⟩ := result
  let S := NativeThreeStar.reduced R d geometry paidThree
  let C := NativeThreeStar.project R d geometry paidThree next
  change (NativeCoreParity.oddOutside S C).card + 1 ≤
    (NativeCoreParity.oddOutside R next).card at paid
  have retained : (NativeCoreParity.oddOutside S C).card ≤ 7 := by omega
  have strict : Nat.card S.D < Nat.card R.D := by
    change Fintype.card S.D + 6 = Fintype.card R.D at drop
    simp only [Nat.card_eq_fintype_card]
    omega
  have colour := NativeSixOdd.normalized_colour R S C sphere higher remote' retained low
    strict smaller (by decide)
  obtain ⟨full, _⟩ := restore colour.some
  exact ⟨full⟩

theorem step (core : V) (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 7)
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
    apply NativeSixOdd.four_supplied R d geometry (by rw [target]; exact four) minimum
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
    · exact NativeSixOdd.paid_supplied R core geometry minimum upper remote odd smaller
        (by decide) paid
    · obtain ⟨v, edge, bound⟩ := low
      have away : v ≠ core := edge.ne.symm
      have three : degree R v = 3 := by
        have lower := minimum v
        have excluded := noFour v away
        omega
      have positive : 0 < (threes R core).card := Finset.card_pos.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, away, three⟩⟩
      by_cases pressure : (NativeCoreParity.oddOutside R core).card < (threes R core).card + 6
      · exact NativeSixOdd.isolated_supplied R core geometry minimum upper remote odd smaller
          (by decide) degrees isolated pressure
      · have one : (threes R core).card = 1 := by omega
        have balance := NativeThreeFringeSupply.curvature_balance R core geometry degrees
        have coreThree : degree R core = 3 := by omega
        exact single R core geometry degrees remote isolated one coreThree odd smaller

/-- Closed actual-dart induction for the intrinsic seven-odd domain. -/
theorem colourable (core : V) (geometry : Geometry R)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 7) :
    (rotationPrimalGraph R).Colorable 4 := by
  generalize size : Nat.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | _ n ih =>
    have low := NativeSixOdd.low_supplied R core geometry upper remote odd
    rcases NativeBoundedNormalization.normalize R core geometry upper remote 7 (by decide) odd low
        with solved | pending
    · exact solved
    · obtain ⟨F, bound⟩ := pending
      have smaller : Smaller F.map := by
        intro W E _ _ _ _ S c sphere _ higher lower count _ strict
        have below : Nat.card S.D < n := by
          have le : Nat.card F.map.D ≤ Nat.card R.D := by
            simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le R F
          omega
        exact ih (Nat.card S.D) below S c sphere higher lower count rfl
      have colour := step F.map F.core F.geometry F.minimum F.upper F.remote bound F.low smaller
      obtain ⟨full, _⟩ := F.reconstruct colour.some
      exact ⟨full⟩

end
end FourColor.NativeSevenOdd
