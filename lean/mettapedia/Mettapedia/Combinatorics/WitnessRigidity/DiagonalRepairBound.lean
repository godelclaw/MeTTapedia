import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairFamily

/-!
# One coefficient controls every feasible retention
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
theorem index (hn : 0 < n) :
    ∃ l : Level n, l ≠ 0 := ⟨⟨1,by omega⟩,fun h => by
  have hh : 1 = (0:ℕ) := congrArg Fin.val h
  omega⟩

theorem limits (hn : 0 < n) (h : Valid r s a) (he : Shape r s t) :
    0 ≤ t ∧ t ≤ step n := by
  obtain ⟨l,hl⟩ := index hn
  obtain ⟨hr,hr'⟩ := h.l (l,false,0)
  obtain ⟨hs,hs'⟩ := h.rgt (l,false,0)
  have hh := he l false 0
  rw [top_source _ _ hl] at hr' hs'
  simp only [change,ite_true,Bool.false_eq_true,ite_false] at hh hr' hs'
  have hu : (0:ℝ) < 2^l.val := by positivity
  constructor
  · apply nonneg_of_mul_nonneg_right _ hu
    linarith
  apply le_of_mul_le_mul_left _ hu
  linarith

theorem covers (h : Valid r s a) (he : Shape r s t) (z : World n) :
    r z ≤ keep n false t z ∧ s z ≤ keep n true t z := by
  rcases z with ⟨l,b,x⟩
  have hr := (h.l (l,b,x)).2
  have hs := (h.rgt (l,b,x)).2
  have hh := he l b x
  have hc := shape n t l b x
  by_cases hl : l = 0
  · subst l
    cases b <;> simp only [change,low_source,low_keep,ite_true,Bool.false_eq_true,ite_false,
      Bool.true_eq_false] at hr hs hh hc ⊢ <;> constructor <;> linarith
  cases b <;> simp only [change,top_source _ _ hl,top_keep _ _ hl,ite_true,
    Bool.false_eq_true,ite_false,Bool.true_eq_false] at hr hs hh hc ⊢ <;> constructor <;> linarith

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
