import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceBounds

/-!
# All small request populations at once
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {k : ℕ}


def Local (k : ℕ) (T : Table A B W) :=
  ∀ v : Fin k → A, ∃ j, ∀ h, Good (T j (v h))

def Fails (v : Fin k → A) (z : A → W → Bool → Bool) := ∃ h, ¬ Good (z (v h))

theorem fail_prob (v : Fin k → A) :
    prob (Fails (W := W) v) ≤ k * (3/4 : ℚ)^Fintype.card W := by
  let P (h : Fin k) (z : A → W → Bool → Bool) := ¬ Good (z (v h))
  have hh (h : Fin k) : prob (P h) = (3/4 : ℚ)^Fintype.card W := by
    exact (one (fun z : W → Bool → Bool => ¬ Good z) (v h)).trans no_pair
  exact (union P).trans (by simp [hh])

theorem local_error (k : ℕ) :
    prob (fun z : Table A B W => ¬ Local k z) ≤
      (Fintype.card A : ℚ)^k * (k * (3/4 : ℚ)^Fintype.card W)^Fintype.card B := by
  let P (v : Fin k → A) (T : Table A B W) := ∀ j, Fails v (T j)
  apply le_trans (b := prob (fun z => ∃ v, P v z))
  · apply mono
    intro z h
    unfold Local at h
    push Not at h
    exact h
  apply (union P).trans
  apply le_trans (b := ∑ _v : Fin k → A, (k * (3/4 : ℚ)^Fintype.card W)^Fintype.card B)
  · apply sum_le_sum
    intro v _
    rw [show prob (P v) = _ from power (Fails (W := W) v) B]
    apply pow_le_pow_left₀ _ (fail_prob v)
    unfold prob
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  simp

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem fine_of_local {T : Table A B W} (hk : 0 < k) (h : Local k T) : Fine T := by
  intro i
  obtain ⟨j,hj⟩ := h (fun _ => i)
  exact ⟨j,hj ⟨0,hk⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
