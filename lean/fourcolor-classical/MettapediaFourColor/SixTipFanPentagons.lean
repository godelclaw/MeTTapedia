import MettapediaFourColor.SixTipFanNative
import MettapediaFourColor.CurvatureSixStarSupply

/-!
# At most seven original pentagons survive outside the eleven-fan cluster

Euler gives seventeen five-valent vertices outside the exceptional hub.
The ten distinct removed petals are five-valent, leaving at most seven
outside the cluster. Merging selected hats can only decrease that bound.
These are source counts, independent of normalization and colouring.
-/
namespace FourColor.SixTipFanPentagons

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open SixTipFanNative (P Model E)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 11) (tri : Triangular rotation)
  (five : ∀ i : Fin 11, i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 6) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

include rotation arity sphere low degrees in
theorem original_count : (CurvatureSixStarSupply.fives G).card = 17 := by
  classical
  have high : CurvatureSixStarSupply.high G = {d.fst} := by
    ext v
    simp only [CurvatureSixStarSupply.high,Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_singleton]
    constructor
    · intro large
      by_contra away
      rcases degrees v away with first | second <;> omega
    · rintro rfl
      rw [arity]
      decide
  have curvature : CurvatureSixStarSupply.negativeCurvature G = 5 := by
    rw [CurvatureSixStarSupply.negativeCurvature,high]
    simp only [Finset.sum_singleton,arity]
  rw [CurvatureSixStarSupply.fives_eq G rotation sphere low,curvature]

abbrev K := ClosedPairedFanQuotient.cluster (m := 5)
  (P rotation d cyclic arity tri five six sphere low)

def remaining : Finset (Vertex (ClosedElevenFanRecognition.Exterior rotation d) 5) :=
  Finset.univ.filter (fun v => v ∉ K rotation d cyclic arity tri five six sphere low ∧
    (Model rotation d cyclic arity tri five six sphere low).degree v = 5)

theorem petal_degree (p : Petal 5) :
    (Model rotation d cyclic arity tri five six sphere low).degree (.inr (some p)) = 5 := by
  have same := (E rotation d cyclic arity tri five six sphere low).degree_eq (.inr (some p))
  exact same.symm.trans (five ⟨(ClosedElevenFanModel.slot p).val + 1,by omega⟩ (by
    intro equal
    have value := congrArg Fin.val equal
    change (ClosedElevenFanModel.slot p).val + 1 = 0 at value
    omega))

include degrees in
theorem old_profile (v : Vertex (ClosedElevenFanRecognition.Exterior rotation d) 5)
    (away : v ∉ K rotation d cyclic arity tri five six sphere low) :
    (Model rotation d cyclic arity tri five six sphere low).degree v = 5 ∨
      (Model rotation d cyclic arity tri five six sphere low).degree v = 6 := by
  let iso := E rotation d cyclic arity tri five six sphere low
  have different : iso v ≠ d.fst := by
    intro same
    have equal : v = .inr none := iso.injective same
    apply away
    rw [equal]
    trivial
  simpa only [iso.degree_eq] using degrees (iso v) different

theorem tip_degree : (Model rotation d cyclic arity tri five six sphere low).degree
    (.inl (P rotation d cyclic arity tri five six sphere low (tip (m := 5)))) = 6 := by
  have same := (E rotation d cyclic arity tri five six sphere low).degree_eq
    (.inl (P rotation d cyclic arity tri five six sphere low (tip (m := 5))))
  exact same.symm.trans six

include degrees in
theorem remaining_bound : (remaining rotation d cyclic arity tri five six sphere low).card ≤ 7 := by
  let A := remaining rotation d cyclic arity tri five six sphere low
  let B : Finset (Vertex (ClosedElevenFanRecognition.Exterior rotation d) 5) :=
    Finset.univ.image (fun p : Petal 5 => .inr (some p))
  let iso := E rotation d cyclic arity tri five six sphere low
  have distinct : Function.Injective (fun p : Petal 5 =>
      (Sum.inr (some p) : Vertex (ClosedElevenFanRecognition.Exterior rotation d) 5)) := by
    intro p q same
    exact Option.some.inj (Sum.inr.inj same)
  have count : B.card = 10 := by
    rw [Finset.card_image_of_injective _ distinct]
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have apart : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v member inside
    have outside := (Finset.mem_filter.mp member).2.1
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp inside
    exact outside True.intro
  have covered : (A ∪ B).image iso ⊆ CurvatureSixStarSupply.fives G := by
    intro v member
    obtain ⟨w,inUnion,rfl⟩ := Finset.mem_image.mp member
    have degree : (Model rotation d cyclic arity tri five six sphere low).degree w = 5 := by
      rcases Finset.mem_union.mp inUnion with outside | inside
      · exact (Finset.mem_filter.mp outside).2.2
      · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp inside
        exact petal_degree rotation d cyclic arity tri five six sphere low p
    have source : G.degree (iso w) = 5 := (iso.degree_eq w).trans degree
    simpa only [CurvatureSixStarSupply.fives,Finset.mem_filter,Finset.mem_univ,true_and]
      using source
  have bound := Finset.card_le_card covered
  rw [Finset.card_image_of_injective _ iso.injective,Finset.card_union_of_disjoint apart,
    count,original_count rotation d arity sphere low degrees] at bound
  change A.card ≤ 7
  omega

end
end FourColor.SixTipFanPentagons
