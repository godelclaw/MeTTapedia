import MettapediaFourColor.OddSingleSixNative
import MettapediaFourColor.CurvatureSixStarSupply

/-!
# At most seven original pentagons survive outside every odd fan cluster

Euler supplies the exact number of original five-valent vertices at every
odd hub width at least seven. All paired petals are distinct and five-valent;
removing them leaves at most seven outside the cluster. Merging selected
hats can only improve that bound. These are source counts, independent of
normalization and colouring.
-/
namespace FourColor.OddSingleSixPentagons

open SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation ExceptionalOverlap
open OddSingleSixNative (P Model E)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 5) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 5), i ≠ 0 → G.degree (PuncturedStarReturns.rim rotation d i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (low : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

variable (positive : 1 ≤ m)

include rotation arity sphere low degrees positive in
theorem original_count : (CurvatureSixStarSupply.fives G).card = 2 * m + 11 := by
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
      omega
  have curvature : CurvatureSixStarSupply.negativeCurvature G = 2 * m - 1 := by
    rw [CurvatureSixStarSupply.negativeCurvature,high]
    simp only [Finset.sum_singleton,arity]
    omega
  rw [CurvatureSixStarSupply.fives_eq G rotation sphere low,curvature]
  omega

abbrev K := ClosedPairedFanQuotient.cluster (m := m + 2)
  (P rotation d cyclic arity tri five six sphere low)

def remaining : Finset (Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2)) :=
  Finset.univ.filter (fun v => v ∉ K rotation d cyclic arity tri five six sphere low ∧
    (Model rotation d cyclic arity tri five six sphere low).degree v = 5)

theorem petal_degree (p : Petal (m + 2)) :
    (Model rotation d cyclic arity tri five six sphere low).degree (.inr (some p)) = 5 := by
  have same := (E rotation d cyclic arity tri five six sphere low).degree_eq (.inr (some p))
  apply same.symm.trans
  apply five
  intro equal
  have value := congrArg Fin.val equal
  have bound := p.1.isLt
  rcases p with ⟨i,b⟩
  cases b <;> simp only [OddSingleSixIndices.slot,Fin.val_mk,Fin.val_zero,
    Bool.false_eq_true,ite_false,ite_true] at value <;> omega

include degrees in
theorem old_profile (v : Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2))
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
    (.inl (P rotation d cyclic arity tri five six sphere low (tip (m := m + 2)))) = 6 := by
  have same := (E rotation d cyclic arity tri five six sphere low).degree_eq
    (.inl (P rotation d cyclic arity tri five six sphere low (tip (m := m + 2))))
  exact same.symm.trans six

include degrees positive in
theorem remaining_bound : (remaining rotation d cyclic arity tri five six sphere low).card ≤ 7 := by
  let A := remaining rotation d cyclic arity tri five six sphere low
  let B : Finset (Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2)) :=
    Finset.univ.image (fun p : Petal (m + 2) => .inr (some p))
  let iso := E rotation d cyclic arity tri five six sphere low
  have distinct : Function.Injective (fun p : Petal (m + 2) =>
      (Sum.inr (some p) : Vertex (OddSingleSixPorts.Exterior rotation d (m := m)) (m + 2))) := by
    intro p q same
    exact Option.some.inj (Sum.inr.inj same)
  have count : B.card = 2 * m + 4 := by
    rw [Finset.card_image_of_injective _ distinct]
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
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
    count,original_count rotation d arity sphere low degrees positive] at bound
  change A.card ≤ 7
  omega

end
end FourColor.OddSingleSixPentagons
