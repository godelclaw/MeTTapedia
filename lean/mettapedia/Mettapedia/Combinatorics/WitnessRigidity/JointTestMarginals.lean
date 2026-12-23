import Mettapedia.Combinatorics.WitnessRigidity.JointTestMixture

/-!
# Finite transport plans and expectation identities
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Finset

variable {X Y I : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π : X × Y → ℝ}

def mean (p f : X → ℝ) : ℝ := ∑ x, p x * f x

theorem mean_add (p f g : X → ℝ) : mean p (f + g) = mean p f + mean p g := by
  simp [mean,mul_add,sum_add_distrib]

theorem mean_scale (p f : X → ℝ) (t : ℝ) : mean p (t • f) = t * mean p f := by
  simp [mean,mul_sum,mul_left_comm t]

theorem mean_const (hp : Law p) (a : ℝ) : mean p (fun _ => a) = a := by
  rw [mean, ← sum_mul,hp.total,one_mul]

/-- Joint mass with prescribed margins. Nonnegativity and the two
margin equations make sense for unnormalized measures as well. -/
structure Joint (p : X → ℝ) (q : Y → ℝ) (π : X × Y → ℝ) : Prop where
  nn : ∀ z, 0 ≤ π z
  row : ∀ x, ∑ y, π (x,y) = p x
  col : ∀ y, ∑ x, π (x,y) = q y

theorem independent (hp : Law p) (hq : Law q) :
    Joint p q (fun z => p z.1 * q z.2) := by
  exact ⟨fun z => mul_nonneg (hp.nn _) (hq.nn _),
    fun x => by simp [← mul_sum,hq.total],fun y => by simp [← sum_mul,hp.total]⟩

namespace Joint

theorem law (h : Joint p q π) (hp : Law p) : Law π := by
  refine ⟨h.nn, ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [h.row]
  exact hp.total

theorem flip (h : Joint p q π) : Joint q p (fun z => π z.swap) :=
  ⟨fun z => h.nn z.swap,h.col,h.row⟩

theorem left (h : Joint p q π) (a : X → ℝ) :
    mean π (fun z => a z.1) = mean p a := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp [← sum_mul,h.row]

theorem right (h : Joint p q π) (b : Y → ℝ) :
    mean π (fun z => b z.2) = mean q b := by
  unfold mean
  rw [Fintype.sum_prod_type,sum_comm]
  simp [← sum_mul,h.col]

theorem le_row (h : Joint p q π) (x : X) (y : Y) : π (x,y) ≤ p x := by
  rw [← h.row]
  exact single_le_sum (f := fun z => π (x,z)) (fun _ _ => h.nn _) (mem_univ y)

theorem le_col (h : Joint p q π) (x : X) (y : Y) : π (x,y) ≤ q y := h.flip.le_row y x

end Joint

end Mettapedia.Combinatorics.WitnessRigidity.JointTest
