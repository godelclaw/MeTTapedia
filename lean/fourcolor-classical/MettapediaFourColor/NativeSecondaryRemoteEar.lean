import MettapediaFourColor.NativeThreeStarOddBudget
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# A remote three-ear removes a secondary degree-seven vertex

The three actual neighbours have degrees seven, six and six. Deleting
the ear leaves degrees six, five and five. Its odd vertex and the odd
secondary vertex pay for the two newly odd neighbours. The marked core
is outside this star, so its odd-resource account does not increase.
All surviving edges and complete colouring witnesses are retained.
The geometric profile and occurrence are explicit hypotheses.
-/
namespace FourColor.NativeSecondaryRemoteEar

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (three : degree R (R.vertOf d) = 3) (core : V)
  (different : core ≠ R.vertOf d)
  (far : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) core)
  (profile : ∀ i : Fin 3, degree R (neighbour R d i) = if i = 0 then 7 else 6)

local notation "S" => reduced R d geometry three
local notation "C" => project R d geometry three core
local notation "secondary" => neighbour R d 0

omit geometry three core different far profile in
theorem near (i : Fin 3) :
    (rotationPrimalGraph R).Adj (R.vertOf d) (neighbour R d i) :=
  ⟨spoke R d i,spoke_source R d i,rfl⟩

include far in
theorem core_away (i : Fin 3) : core ≠ neighbour R d i := by
  intro same
  apply far
  rw [same]
  exact near R d i

include geometry three different in
theorem original_away (v : EulerianDartDeletion.Vertex R (keep R d)) (away : v ≠ C) :
    v.val ≠ core := by
  intro same
  exact away (Subtype.ext (same.trans (project_value R d geometry three core different).symm))

include geometry three profile in
theorem not_secondary (v : EulerianDartDeletion.Vertex R (keep R d))
    (member : v ∈ NativeCoreParity.oddOutside S C) : v.val ≠ secondary := by
  intro same
  have adjacent := near R d 0
  have balance := degree_loss R d geometry three v
  rw [same,ite_eq_left adjacent,profile 0] at balance
  simp only [ite_true] at balance
  have six : degree S v = 6 := by omega
  have odd := (Finset.mem_filter.mp member).2.2
  simp [six,Nat.odd_iff] at odd

include geometry three different far profile in
theorem odd_budget : (NativeCoreParity.oddOutside S C).card ≤
    (NativeCoreParity.oddOutside R core).card := by
  let move (v : EulerianDartDeletion.Vertex R (keep R d)) : V :=
    if v.val = neighbour R d 1 then R.vertOf d
    else if v.val = neighbour R d 2 then secondary else v.val
  apply Finset.card_le_card_of_injOn move
  · intro v member
    have away := (Finset.mem_filter.mp member).2.1
    have odd := (Finset.mem_filter.mp member).2.2
    by_cases first : v.val = neighbour R d 1
    · simp only [move,ite_eq_left first]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different.symm,by rw [three]; decide⟩
    · by_cases second : v.val = neighbour R d 2
      · simp only [move,ite_eq_right first,ite_eq_left second]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (core_away R d core far 0).symm,by rw [profile 0]; decide⟩
      · simp only [move,ite_eq_right first,ite_eq_right second]
        have zeroth := not_secondary R d geometry three core profile v member
        have notNear : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) v.val := by
          rintro ⟨x,source,target⟩
          obtain ⟨i,same⟩ := hub_dart R d geometry three x source
          have reading : neighbour R d i = v.val :=
            (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
          fin_cases i
          · exact zeroth reading.symm
          · exact first reading.symm
          · exact second reading.symm
        have balance := degree_loss R d geometry three v
        rw [ite_eq_right notNear,Nat.add_zero] at balance
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          original_away R d geometry three core different v away,balance ▸ odd⟩
  · intro a ha b hb same
    have a0 := not_secondary R d geometry three core profile a ha
    have b0 := not_secondary R d geometry three core profile b hb
    have ah := (retained_vertex_iff R d geometry three a.val).mp a.property
    have bh := (retained_vertex_iff R d geometry three b.val).mp b.property
    have n0 := neighbour_away R d (0 : Fin 3)
    simp only [move] at same
    split_ifs at same <;> apply Subtype.ext <;> grind

include geometry three profile in
theorem neighbour_lower (v : V)
    (adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) v) : 6 ≤ degree R v := by
  obtain ⟨x,source,target⟩ := adjacent
  obtain ⟨i,same⟩ := hub_dart R d geometry three x source
  have reading : neighbour R d i = v :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
  rw [← reading,profile]
  split_ifs <;> omega

include geometry three profile in
theorem minimum (old : ∀ v, 3 ≤ degree R v) : ∀ v, 3 ≤ degree S v := by
  intro v
  have balance := degree_loss R d geometry three v
  by_cases adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) v.val
  · have lower := neighbour_lower R d geometry three profile v.val adjacent
    rw [ite_eq_left adjacent] at balance
    omega
  · rw [ite_eq_right adjacent,Nat.add_zero] at balance
    rw [balance]
    exact old v.val

include geometry three different profile in
theorem upper (old : ∀ v, v ≠ core → v ≠ secondary → degree R v ≤ 6) :
    ∀ v, v ≠ C → degree S v ≤ 6 := by
  intro v away
  have balance := degree_loss R d geometry three v
  by_cases same : v.val = secondary
  · rw [same,ite_eq_left (near R d 0),profile 0] at balance
    simp only [ite_true] at balance
    omega
  · have higher := old v.val (original_away R d geometry three core different v away) same
    omega

include geometry three different profile in
theorem remote
    (old : ∀ v, v ≠ core → v ≠ R.vertOf d →
      ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v) :
    ∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v := by
  intro v away absent
  have fromCore : ¬ (rotationPrimalGraph R).Adj core v.val := by
    intro edge
    apply absent
    apply (induced_adjacency R d geometry three C v).mpr
    simpa only [project_value R d geometry three core different] using edge
  have bound := old v.val (original_away R d geometry three core different v away)
    ((retained_vertex_iff R d geometry three v.val).mp v.property) fromCore
  have balance := degree_loss R d geometry three v
  by_cases adjacent : (rotationPrimalGraph R).Adj (R.vertOf d) v.val
  · have lower := neighbour_lower R d geometry three profile v.val adjacent
    rw [ite_eq_left adjacent] at balance
    omega
  · rw [ite_eq_right adjacent,Nat.add_zero] at balance
    omega

include geometry three different far in
theorem low
    (old : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) :
    ∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4 := by
  obtain ⟨v,edge,bound⟩ := old
  have away : v ≠ R.vertOf d := by
    intro same
    exact far (same ▸ edge.symm)
  let next := project R d geometry three v
  have value : next.val = v := project_value R d geometry three v away
  refine ⟨next,?_,?_⟩
  · apply (induced_adjacency R d geometry three C next).mpr
    simpa only [project_value R d geometry three core different,value] using edge
  · have balance := degree_loss R d geometry three next
    rw [value] at balance
    omega

include geometry three different far profile in
theorem supplied
    (oldMinimum : ∀ v, 3 ≤ degree R v)
    (oldUpper : ∀ v, v ≠ core → v ≠ secondary → degree R v ≤ 6)
    (oldRemote : ∀ v, v ≠ core → v ≠ R.vertOf d →
      ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (oldLow : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4) :
    Geometry S ∧ (∀ v, 3 ≤ degree S v) ∧
      (∀ v, v ≠ C → degree S v ≤ 6) ∧
      (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v) ∧
      (NativeCoreParity.oddOutside S C).card ≤ (NativeCoreParity.oddOutside R core).card ∧
      (∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4) ∧
      Nat.card (S).D + 6 = Nat.card R.D ∧
      (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
        ∃ whole : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v : EulerianDartDeletion.Vertex R (keep R d), whole v.val = colour v) := by
  refine ⟨sphere_reduced R d geometry three,
    minimum R d geometry three profile oldMinimum,
    upper R d geometry three core different profile oldUpper,
    remote R d geometry three core different profile oldRemote,
    odd_budget R d geometry three core different far profile,
    low R d geometry three core different far oldLow,?_,reconstruct R d geometry three⟩
  simpa only [Nat.card_eq_fintype_card] using dart_count R d geometry three

include geometry three different far profile in
theorem colourable
    (oldMinimum : ∀ v, 3 ≤ degree R v)
    (oldUpper : ∀ v, v ≠ core → v ≠ secondary → degree R v ≤ 6)
    (oldRemote : ∀ v, v ≠ core → v ≠ R.vertOf d →
      ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (oldOdd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (oldLow : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (parent : RotationSystem.{0, 0, 0} W F)
    (size : Nat.card R.D ≤ Nat.card parent.D)
    (smaller : NativeTwoSeamContinuation.Smaller parent) :
    (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨sphere,minimum,higher,lower,account,fringe,count,rebuild⟩ :=
    supplied R d geometry three core different far profile oldMinimum oldUpper oldRemote oldLow
  have strict : Nat.card (S).D < Nat.card parent.D := by omega
  have colour := smaller S C sphere minimum higher lower (account.trans oldOdd) fringe strict
  obtain ⟨whole,_⟩ := rebuild colour.some
  exact ⟨whole⟩

end
end FourColor.NativeSecondaryRemoteEar
