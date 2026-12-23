import MettapediaFourColor.LocalPortHigh
import MettapediaFourColor.LocalPortAllFive

/-!
# Curvature needs at least three high vertices

All fives must touch a high vertex, but every high vertex spends at
least one place on a neighbour other than a five. Subtracting the
negative curvature on both sides leaves twelve at most five times
the number of high vertices.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph CurvatureSixStarSupply
noncomputable section

theorem charge {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (need : ∀ x, G.degree x = 5 → ∃ y, G.Adj x y ∧ 7 ≤ G.degree y)
    (miss : ∀ y, 7 ≤ G.degree y → ∃ z, G.Adj y z ∧ G.degree z ≠ 5) :
    (fives G).card ≤ negativeCurvature G + 5 * highCount G := by
  classical
  let row := fun y => (G.neighborFinset y) ∩ fives G
  have cover : fives G ⊆ (high G).biUnion row := by
    intro x hx
    obtain ⟨y,e,d⟩ := need x (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,hx⟩⟩
  have cost (y) (hy : y ∈ high G) : (row y).card ≤ G.degree y - 6 + 5 := by
    have d : 7 ≤ G.degree y := (Finset.mem_filter.mp hy).2
    obtain ⟨z,e,h⟩ := miss y d
    have lt : row y ⊂ G.neighborFinset y := by
      refine ⟨Finset.inter_subset_left,fun sub => h ?_⟩
      have mem := sub ((G.mem_neighborFinset _ _).mpr e)
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp mem).2).2
    have num := Finset.card_lt_card lt
    rw [G.card_neighborFinset_eq_degree] at num
    omega
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ ∑ y ∈ high G, (row y).card := Finset.card_biUnion_le
    _ ≤ ∑ y ∈ high G, (G.degree y - 6 + 5) := Finset.sum_le_sum cost
    _ = _ := by simp [Finset.sum_add_distrib,negativeCurvature,highCount,Nat.mul_comm]

end
end FourColor.Augment.Local.Port.Wheel

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance : Fintype (OrbitFace (original A small pt).toRotationSystem) := Fintype.ofFinite _
open ReferenceCurvatureLocalization

theorem other_neighbour (y : OrbitFace (original A small pt).toRotationSystem)
    (large : 5 ≤ (dualGraph A small pt).degree y) :
    ∃ z, (dualGraph A small pt).Adj y z ∧ (dualGraph A small pt).degree z ≠ 5 := by
  by_contra! h
  obtain ⟨z,e⟩ := (degree_pos_iff_exists_adj (G := dualGraph A small pt) (v := y)).mp (by omega)
  let d : (dualGraph A small pt).Dart := ⟨(y,z),e⟩
  let n := (dualGraph A small pt).degree y - 5
  have deg : (dualGraph A small pt).degree d.fst = n + 5 := (Nat.sub_add_cancel large).symm
  exact rule A small pt _ (Thread.order n) (Thread.allowed n) (Thread.solve n) d deg
    (fun i => h _ (EvenWheelBoundaryReading.petal_adjacent
      (rotation (original A small pt) (native A small pt)) d (-i)))

theorem three_high : 3 ≤ highCount A small pt := by
  have bound := charge (dualGraph A small pt) (high_neighbour A small pt)
    (fun y d => other_neighbour A small pt y (by omega))
  rw [fives_eq A small pt] at bound
  change 12 + negativeCurvature A small pt ≤
    negativeCurvature A small pt + 5 * highCount A small pt at bound
  omega

theorem curvature_floor : 3 ≤ negativeCurvature A small pt :=
  (three_high A small pt).trans (CurvatureSixStarSupply.highCount_le_negativeCurvature _)

theorem no_low_sphere (low : ∀ v, (dualGraph A small pt).degree v ≤ 6) : False := by
  have pos := three_high A small pt
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (high A small pt).card from
    lt_of_lt_of_le (by decide : 0 < 3) pos)
  exact (not_le_of_gt (show 7 ≤ (dualGraph A small pt).degree y from
    (Finset.mem_filter.mp hy).2)) (low y)

theorem size :
    Fintype.card (OrbitFace (original A small pt).toRotationSystem) ≤
      24 + 3 * negativeCurvature A small pt + 7 * highCount A small pt := by
  have eq : Dual.Crown.attached (dualGraph A small pt) =
      CurvatureSixStarSupply.fives (dualGraph A small pt) := by
    refine Finset.filter_true_of_mem ?_
    intro x hx
    obtain ⟨y,e,d⟩ := high_neighbour A small pt x (Finset.mem_filter.mp hx).2
    exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩,e⟩
  have h := Dual.Crown.residual A small pt
  rw [eq,fives_eq A small pt,Nat.sub_self] at h
  simpa only [Nat.zero_div,Nat.mul_zero,Nat.add_zero] using h

end
end FourColor.Augment.Local.Port.Wheel
