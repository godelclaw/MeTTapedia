import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphQuadratic

/-!
# Primal and dual bounds with no translation invariance assumption
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y M A K : Type*} [Fintype M] {R : Y → Y → Prop}
variable {c : M → ℤ} {u : M → Y → ℤ} {o : M} {D : ℤ}

variable [Fintype Y] {H : Y → Y → ℝ}

def Fits (R : Y → Y → Prop) (H : Y → Y → ℝ) :=
  Positive H ∧ ∀ y z, ¬ R y z → H y z = 0

def Opposite (R : Y → Y → Prop) (y z : Y) := y = z ∨ ¬ R y z

theorem Certificate.fits (h : Certificate R c u o D) : Fits R (Gram c u) :=
  ⟨gram_positive h.nonnegative u,fun y z hn => by rw [Gram,h.supported y z hn];simp⟩

theorem Certificate.diag (h : Certificate R c u o D) :
    trace (Gram c u) = (Fintype.card Y : ℝ) * D := by
  simp [trace,Gram,h.diagonal]

theorem Certificate.primal (h : Certificate R c u o D) :
    (c o : ℝ) * (Fintype.card Y * Fintype.card Y) ≤ entries (Gram c u) := by
  have hp : Positive (fun _ _ : Y => (1 : ℝ)) := by
    intro v
    simp only [quad,one_mul,← mul_sum,← sum_mul,← sq]
    exact sq_nonneg _
  simpa [entries] using h.floor hp

theorem Certificate.ceiling {S : Y → Y → Prop} (h : Certificate S c u o D)
    (hi : ∀ y z, R y z → S y z → y = z) (hh : Fits R H) :
    (c o : ℝ) * entries H ≤ (D : ℝ) * trace H := by
  refine (h.floor hh.1).trans_eq ?_
  unfold trace
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · rw [Gram,h.diagonal,mul_comm]
  intro z _ hne
  by_cases hr : R y z
  · have hn : ¬ S y z := fun hs => hne (hi y z hr hs).symm
    rw [Gram,h.supported y z hn];simp
  rw [hh.2 _ _ hr,zero_mul]

variable [Fintype A]

theorem Certificate.dual (h : Certificate (Opposite R) c u o D)
    {B : (A → Y) → (A → Y) → ℝ} (hb : Fits (Power A R) B) :
    (c o : ℝ) ^ Fintype.card A * entries B ≤ (D : ℝ) ^ Fintype.card A * trace B := by
  have hi : ∀ y z : A → Y, Power A R y z → Power A (Opposite R) y z → y = z :=
    fun _ _ hr hs => funext (fun a => (hs a).resolve_right (not_not.mpr (hr a)))
  simpa [weight] using h.compose.ceiling hi hb

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
