import MettapediaFourColor.NativeSecondaryCoreFold

/-!
# A four-valent core with one three-valent neighbour has a closed repair

Sphere geometry supplies a legal opposite pair. Its absorbed vertices must
include the three-valent neighbour: an unmerged three-star would leave a
one-valent vertex after folding, impossible in a loopless triangular sphere.
The absorbed odd vertex pays one slot. Every other original vertex has
degree five or six, so the remote lower bound survives independently of
which legal orientation was supplied. The closed seven-odd theorem then
colours the actual child and reconstructs the complete input.
-/
namespace FourColor.NativeFourCoreEarColouring
open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (legal : LegalPair R d)
local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "c" => neighbour R d 0

include geometry four minimum legal in
theorem unmerged_not_three (i : Fin 4) (unmerged : i = 1 ∨ i = 3) :
    degree R (neighbour R d i) ≠ 3 := by
  intro three
  let v := q (neighbour R d i)
  have away := NativeOffCoreFourDegree.odd_away R d geometry four legal i unmerged
  have balance := NativeCoreFourUpper.degree_balance R d geometry four minimum legal v away
  have lower := NativeTriangularMinimum.minimum_two S
    (sphere_reduced R d geometry four minimum legal) v
  have fixed := NativeOffCoreFourDegree.odd_label R d geometry four i unmerged
  change degree S v + 2*(if label R d (neighbour R d 1) = v.val then 1 else 0) +
    2*(if label R d (neighbour R d 3) = v.val then 1 else 0) = degree R v.val at balance
  have source : v.val = neighbour R d i := fixed
  rw [source,three] at balance
  rcases unmerged with rfl | rfl
  · rw [ite_eq_left fixed] at balance
    omega
  · rw [ite_eq_left fixed] at balance
    omega

include geometry four minimum legal in
theorem ear_selected (ear : V) (three : degree R ear = 3)
    (edge : (rotationPrimalGraph R).Adj (R.vertOf d) ear) :
    Identified R d ear := by
  obtain ⟨e,source,target⟩ := edge
  obtain ⟨i,same⟩ := hub_dart R d geometry four e source
  have atEar : neighbour R d i = ear :=
    (congrArg (fun x => R.vertOf (R.alpha x)) same).trans target
  have atThree : degree R (neighbour R d i) = 3 := atEar.symm ▸ three
  fin_cases i
  · exact Or.inr (Or.inl atEar.symm)
  · exact (unmerged_not_three R d geometry four minimum legal 1 (Or.inl rfl) atThree).elim
  · exact Or.inr (Or.inr atEar.symm)
  · exact (unmerged_not_three R d geometry four minimum legal 3 (Or.inr rfl) atThree).elim

include legal in
theorem unabsorbed (v : FoldVertex R d) (away : v ≠ q c) : ¬ Identified R d v.val := by
  intro marked
  apply away
  apply Subtype.ext
  exact (label_retained R d v).symm.trans
    (((label_eq_first_iff R d v.val).mpr marked).trans (label_first R d).symm)

include geometry four minimum legal in
theorem odd_drop (ear : V) (three : degree R ear = 3) (marked : Identified R d ear) :
    (NativeCoreParity.oddOutside S (q c)).card + 1 ≤
      (NativeCoreParity.oddOutside R (R.vertOf d)).card := by
  let next := NativeCoreParity.oddOutside S (q c)
  have earAway : ear ≠ R.vertOf d := by
    intro same
    have equal := congrArg (degree R) same
    omega
  have subset : insert ear (next.image Subtype.val) ⊆
      NativeCoreParity.oddOutside R (R.vertOf d) := by
    intro v member
    rcases Finset.mem_insert.mp member with rfl | within
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,earAway,by rw [three]; decide⟩
    · obtain ⟨w,kept,rfl⟩ := Finset.mem_image.mp within
      obtain ⟨away,odd⟩ := (Finset.mem_filter.mp kept).2
      have original := (NativeCoreParity.four_parity R d geometry four minimum legal w away).mp odd
      have different : w.val ≠ R.vertOf d := fun same =>
        unabsorbed R d legal w away (Or.inl same)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,original⟩
  have absent : ear ∉ next.image Subtype.val := by
    rintro member
    obtain ⟨v,kept,same⟩ := Finset.mem_image.mp member
    have away := (Finset.mem_filter.mp kept).2.1
    exact unabsorbed R d legal v away (same.symm ▸ marked)
  have count := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem absent,
    Finset.card_image_of_injective _ Subtype.val_injective] at count
  exact count

include geometry four minimum legal in
theorem folded_colour (ear : V) (three : degree R ear = 3)
    (marked : Identified R d ear)
    (upper : ∀ v, degree R v ≤ 6)
    (high : ∀ v, v ≠ R.vertOf d → v ≠ ear → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (R.vertOf d)).card ≤ 8) :
    (rotationPrimalGraph R).Colorable 4 := by
  have higher := NativeCoreFourUpper.upper R d geometry four minimum legal (fun v _ => upper v)
  have remote : ∀ v, v ≠ q c → ¬ (rotationPrimalGraph S).Adj (q c) v → 5 ≤ degree S v := by
    intro v away far
    rw [NativeCoreFourFold.remote_degree R d geometry four minimum legal v away far]
    apply high v.val
    · exact fun same => unabsorbed R d legal v away (Or.inl same)
    · exact fun same => unabsorbed R d legal v away (same.symm ▸ marked)
  have count := odd_drop R d geometry four minimum legal ear three marked
  have paid : (NativeCoreParity.oddOutside S (q c)).card ≤ 7 := by omega
  have colour := NativeSevenOdd.colourable S (q c)
    (sphere_reduced R d geometry four minimum legal) higher remote paid
  obtain ⟨full,_⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum legal colour.some
  exact ⟨full⟩

omit d four minimum legal in
include geometry in
theorem supplied (core ear : V) (coreFour : degree R core = 4)
    (earThree : degree R ear = 3)
    (edge : (rotationPrimalGraph R).Adj core ear)
    (upper : ∀ v, degree R v ≤ 6)
    (high : ∀ v, v ≠ core → v ≠ ear → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 8) :
    (rotationPrimalGraph R).Colorable 4 := by
  have minimum : ∀ v, 3 ≤ degree R v := by
    intro v
    by_cases same : v = core
    · rw [same,coreFour]; decide
    by_cases atEar : v = ear
    · rw [atEar,earThree]
    · have bound := high v same atEar
      omega
  obtain ⟨d,atCore⟩ := EulerianSphere.vertex_surjective R geometry core
  have four : degree R (R.vertOf d) = 4 := by rw [atCore]; exact coreFour
  obtain ⟨x,source,nativeFour,legal⟩ :=
    EulerianFourStarSupply.supplied_fold R d geometry four minimum
  have sourceCore : R.vertOf x = core := source.trans atCore
  have near : (rotationPrimalGraph R).Adj (R.vertOf x) ear := sourceCore.symm ▸ edge
  have marked := ear_selected R x geometry nativeFour minimum legal ear earThree near
  apply folded_colour R x geometry nativeFour minimum legal ear earThree marked upper
  · simpa only [sourceCore] using high
  · simpa only [sourceCore] using odd

end
end FourColor.NativeFourCoreEarColouring
