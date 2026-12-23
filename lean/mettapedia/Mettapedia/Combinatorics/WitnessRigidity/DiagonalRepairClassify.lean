import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairResidual

/-!
# The entire set of maximal retentions is a segment
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
theorem touch (h : Final r s a) (z : World n) :
    r z = source n false z ∨ s z = source n true z := by
  by_contra! hh
  have hr := ((h.1.l z).2).lt_of_ne hh.1
  have hs := ((h.1.rgt z).2).lt_of_ne hh.2
  have hd := disjoint_left.mp (AgreementRepair.disjoint h.2)
  exact hd (mem_filter.mpr ⟨mem_univ z,sub_pos.mpr hr⟩)
    (mem_filter.mpr ⟨mem_univ z,sub_pos.mpr hs⟩)

theorem maximal_iff (hn : 0 < n) :
    Final r s a ↔ ∃ t, 0 ≤ t ∧ t ≤ step n ∧
      r = keep n false t ∧ s = keep n true t ∧ a = amount n t := by
  constructor
  · intro h
    obtain ⟨t,he⟩ := kernel.mp h.1.agree
    obtain ⟨hl,hu⟩ := limits hn h.1 he
    have hh (z) : r z = keep n false t z ∧ s z = keep n true t z := by
      obtain ⟨h₁,h₂⟩ := covers h.1 he z
      have h₃ := (inside hl hu false z).2
      have h₄ := (inside hl hu true z).2
      have hz := touch h z
      rcases z with ⟨l,b,x⟩
      have hd := (he l b x).trans (shape n t l b x).symm
      unfold change at hd
      rcases hz with hz|hz <;> constructor <;> linarith
    have hr := funext (fun z => (hh z).1)
    refine ⟨t,hl,hu,hr,funext (fun z => (hh z).2),?_⟩
    rw [← h.1.total₁,hr,keep_sum]
  rintro ⟨t,hl,hu,rfl,rfl,rfl⟩
  exact final_point hn hl hu

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
