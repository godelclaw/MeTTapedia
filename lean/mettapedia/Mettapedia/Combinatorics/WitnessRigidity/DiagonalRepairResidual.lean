import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairBound

/-!
# Each point exhausts all further agreement in its remainder
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
def rest (n : ℕ) (b : Bool) (t : ℝ) := source n b - keep n b t

theorem low_zero (n : ℕ) (b : Bool) (x : Fin 3) (t : ℝ) :
    rest n b t (0,b,x) = 0 := by simp [rest,low_keep,low_source]

theorem high_zero (b : Bool) {l : Level n} (hl : l ≠ 0) (x : Fin 3) (t : ℝ) :
    rest n b t (l,!b,x) = 0 := by simp [rest,top_keep _ _ hl,top_source _ _ hl]

theorem no_overlap (n : ℕ) (t : ℝ) (z : World n) :
    rest n false t z = 0 ∨ rest n true t z = 0 := by
  rcases z with ⟨l,b,x⟩
  by_cases hl : l = 0
  · subst l
    cases b
    · exact Or.inl (low_zero ..)
    exact Or.inr (low_zero ..)
  cases b
  · exact Or.inr (high_zero true hl x t)
  exact Or.inl (high_zero false hl x t)

theorem final_point (hn : 0 < n) (h : 0 ≤ t) (ht : t ≤ step n) :
    Final (keep n false t) (keep n true t) (amount n t) := by
  refine ⟨valid h ht,?_⟩
  intro p q hp hq hu hv he
  obtain ⟨l,hl⟩ := index hn
  obtain ⟨a,ha⟩ := kernel.mp he
  have hz : a = 0 := by
    have hh := ha 0 false 0
    have hk := ha l false 0
    have hx := hu _ (low_zero n false 0 t)
    have hy := hv _ (high_zero true hl 0 t)
    change q (l,false,0) = 0 at hy
    simp [change,hx] at hh
    simp [change,hy] at hk
    have h₁ : 0 ≤ a := nonneg_of_mul_nonneg_right
      ((hp.nn _).trans_eq hk) (by positivity)
    linarith [hq.nn (0,false,0)]
  have heq : p = q := by
    funext z
    rcases z with ⟨i,b,x⟩
    simpa [change,hz,sub_eq_zero] using ha i b x
  have hp0 : p = 0 := by
    funext z
    rcases no_overlap n t z with hz|hz
    · exact hu z hz
    exact (congrFun heq z).trans (hv z hz)
  have := hp.total
  simp [hp0] at this

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
