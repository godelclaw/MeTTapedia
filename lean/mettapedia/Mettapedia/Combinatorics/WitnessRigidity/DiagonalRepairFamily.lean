import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairBase

/-!
# All points on a line segment give exact agreement
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
def Valid (r s : World n → ℝ) (a : ℝ) :=
  Core (read n) (read n) (source n false) (source n true) r s a

def Final (r s : World n → ℝ) (a : ℝ) :=
  AgreementRepair.Maximal (read n) (read n) (source n false) (source n true) r s a

def Shape (r s : World n → ℝ) (t : ℝ) :=
  ∀ l b x, change r s l b x = if b then -(2^l.val*t) else 2^l.val*t

theorem shape (n : ℕ) (t : ℝ) : Shape (keep n false t) (keep n true t) t := by
  intro l b x
  cases b <;> simp [change,keep,ramp]

theorem inside (h : 0 ≤ t) (ht : t ≤ step n) (b : Bool) (x : World n) :
    0 ≤ keep n b t x ∧ keep n b t x ≤ source n b x := by
  rcases x with ⟨l,c,x⟩
  by_cases hl : l = 0
  · subst l
    rw [low_keep,low_source]
    split <;> constructor <;> linarith
  rw [top_keep _ _ hl,top_source _ _ hl]
  split
  · exact ⟨by positivity,mul_le_mul_of_nonneg_left ht (by positivity)⟩
  simp

theorem valid (h : 0 ≤ t) (ht : t ≤ step n) :
    Valid (keep n false t) (keep n true t) (amount n t) :=
  ⟨inside h ht _,inside h ht _,keep_sum ..,keep_sum ..,kernel.mpr ⟨t,shape n t⟩⟩

theorem greedy (n : ℕ) (b : Bool) (z : World n) :
    keep n b 0 z = min (source n false z) (source n true z) := by
  rcases z with ⟨l,c,x⟩
  by_cases hl : l = 0
  · subst l
    simp [low_keep,low_source]
  have hh := pos n
  cases c <;> simp [top_keep _ _ hl,top_source _ _ hl,
    mul_nonneg (show (0:ℝ) ≤ 2^l.val by positivity) hh.le]

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
