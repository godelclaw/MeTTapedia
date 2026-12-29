import Mettapedia.Combinatorics.WitnessRigidity.LabelOptimal

/-!
# Resampling one coordinate in a finite product
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Ω : Type*}

def resample (k : K) (z : (K → Ω) × Ω) :=
  (Function.update z.1 k z.2,z.1 k)

theorem twice (k : K) : Function.Involutive (resample (Ω := Ω) k) := by
  rintro ⟨w,u⟩
  simp [resample]

variable [Fintype K] [Fintype Ω] [Nonempty Ω]

theorem local_count (k : K) (f : Ω → ℕ) {c : ℕ}
    (hf : c * (∑ u, f u) = Fintype.card Ω) (R : (K → Ω) → ℕ)
    (hr : ∀ w u, R (Function.update w k u) = R w) :
    c * (∑ w, f (w k) * R w) = ∑ w, R w := by
  have he : (∑ z : (K → Ω) × Ω, f (z.1 k) * R z.1) =
      ∑ z : (K → Ω) × Ω, f z.2 * R z.1 := by
    refine Fintype.sum_equiv (twice k).toPerm _ _ fun z => ?_
    change f (z.1 k) * R z.1 = f (z.1 k) * R (Function.update z.1 k z.2)
    rw [hr]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [sum_const,card_univ,smul_eq_mul,← sum_mul,← mul_sum] at he
  apply Nat.eq_of_mul_eq_mul_left (show 0 < Fintype.card Ω from Fintype.card_pos)
  rw [mul_left_comm,he,← mul_assoc,hf]

theorem marginal (k : K) (f : Ω → ℕ) {c : ℕ} (hf : c * (∑ u, f u) = Fintype.card Ω) :
    c * (∑ w : K → Ω, f (w k)) = Fintype.card (K → Ω) := by
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using
    local_count k f hf (fun _ => 1) (fun _ _ => rfl)

theorem pair_count {j k : K} (h : j ≠ k) (f g : Ω → ℕ) {c : ℕ}
    (hf : c * (∑ u, f u) = Fintype.card Ω) (hg : c * (∑ u, g u) = Fintype.card Ω) :
    c^2 * (∑ w : K → Ω, f (w j) * g (w k)) = Fintype.card (K → Ω) := by
  have he := local_count j f hf (fun w => g (w k)) (fun w u => by simp [Ne.symm h])
  rw [sq,mul_assoc,he,marginal k g hg]

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
