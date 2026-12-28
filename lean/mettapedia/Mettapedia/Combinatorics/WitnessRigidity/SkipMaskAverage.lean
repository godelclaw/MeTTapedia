import Mettapedia.Combinatorics.WitnessRigidity.SkipMaskCount

/-!
# From pointwise mask counts to one common mask of large mass
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipMask
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
variable {μ : X → ℝ} {D : ℝ} {P : X → Prop}

theorem many (hμ : ∀ x, 0 ≤ μ x) (hD : 0 ≤ D) (s : X → Finset Y)
    (h : ∀ x, P x → (Fintype.card Y : ℝ) ≤ D * (s x).card) :
    ∃ y, bulk μ P ≤ D * bulk μ (fun x => P x ∧ y ∈ s x) := by
  let f y := bulk μ (fun x => P x ∧ y ∈ s x)
  obtain ⟨y,_,hy⟩ := exists_max_image univ f univ_nonempty
  refine ⟨y,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card Y from by exact_mod_cast Fintype.card_pos)
  calc
    _ ≤ D * ∑ z, f z := by
      unfold f bulk
      rw [sum_comm (s := (univ : Finset Y)),mul_sum,mul_sum]
      apply sum_le_sum
      intro x _
      by_cases hp : P x
      · have hh : (∑ z, keep μ (fun v => P v ∧ z ∈ s v) x) = (s x).card * μ x := by
          simp [keep,hp]
        rw [hh,← mul_assoc,keep,ite_eq_left hp]
        exact mul_le_mul_of_nonneg_right (h x hp) (hμ x)
      · simp [keep,hp]
    _ ≤ D * ∑ _z : Y, f y := mul_le_mul_of_nonneg_left (sum_le_sum hy) hD
    _ = _ := by simp [nsmul_eq_mul,f]; ring

theorem single (hμ : ∀ x, 0 ≤ μ x) (P : X → Prop) (g : X → Y) :
    ∃ y, bulk μ P ≤ Fintype.card Y * bulk μ (fun x => P x ∧ g x = y) := by
  obtain ⟨y,hy⟩ := many hμ (Nat.cast_nonneg (Fintype.card Y) (α := ℝ))
    (fun x => ({g x} : Finset Y)) (P := P) (fun _ _ => by simp)
  exact ⟨y,by simpa [eq_comm] using hy⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipMask
