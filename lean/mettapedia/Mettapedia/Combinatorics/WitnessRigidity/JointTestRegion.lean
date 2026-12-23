import Mettapedia.Combinatorics.WitnessRigidity.JointTestMinor

/-!
# Each expected loss cuts out a compact convex region of the transport polytope
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

def region (p : X → ℝ) (q : Y → ℝ) (f : X × Y → ℝ) : Set (X × Y → ℝ) :=
  {π | Joint p q π ∧ mean π f ≤ 0}

theorem convex_region (f : X × Y → ℝ) : Convex ℝ (region p q f) := by
  rintro π ⟨h,hf⟩ ρ ⟨k,kf⟩ a b ha hb he
  refine ⟨⟨fun z => add_nonneg (mul_nonneg ha (h.nn z)) (mul_nonneg hb (k.nn z)), ?_, ?_⟩, ?_⟩
  · intro x
    simp [sum_add_distrib,← mul_sum,h.row,k.row,← add_mul,he]
  · intro y
    simp [sum_add_distrib,← mul_sum,h.col,k.col,← add_mul,he]
  · have hh := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hf)
      (mul_nonpos_of_nonneg_of_nonpos hb kf)
    simpa [mean,mul_sum,add_mul,mul_assoc,sum_add_distrib] using hh

theorem closed_region (f : X × Y → ℝ) : IsClosed (region p q f) := by
  have he : region p q f =
      (⋂ z, {π : X × Y → ℝ | 0 ≤ π z}) ∩
      (⋂ x, {π | ∑ y, π (x,y) = p x}) ∩
      (⋂ y, {π | ∑ x, π (x,y) = q y}) ∩
      {π | mean π f ≤ 0} := by
    ext π
    simp only [region, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨h.1.nn,h.1.row⟩,h.1.col⟩,h.2⟩,
      fun h => ⟨⟨h.1.1.1,h.1.1.2,h.1.2⟩,h.2⟩⟩
  rw [he]
  refine (((isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
    (isClosed_iInter fun x => isClosed_eq ?_ continuous_const)).inter
    (isClosed_iInter fun y => isClosed_eq ?_ continuous_const)).inter
    (isClosed_le ?_ continuous_const)
  · exact continuous_finsetSum _ fun _ _ => continuous_apply _
  · exact continuous_finsetSum _ fun _ _ => continuous_apply _
  · exact continuous_finsetSum _ fun _ _ => (continuous_apply _).mul continuous_const

theorem compact_region (f : X × Y → ℝ) : IsCompact (region p q f) := by
  apply (isCompact_Icc (a := 0) (b := fun z : X × Y => p z.1)).of_isClosed_subset
    (closed_region f)
  intro π h
  exact ⟨h.1.nn,fun z => h.1.le_row z.1 z.2⟩

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
