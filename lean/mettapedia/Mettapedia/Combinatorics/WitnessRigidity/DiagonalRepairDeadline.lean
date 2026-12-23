import Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepairSteps

/-!
# An integer lower bound for arbitrary exact histories, even those through nonmaximal states
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
open Finset JointTest LayerTransport AgreementRepair
open scoped Classical
variable {n : ℕ} {a t : ℝ} {r s : World n → ℝ}
variable {u : ℝ} {p q : World n → ℝ} {m : ℕ}
variable {k B h i j : ℕ}

theorem finish (n k : ℕ) : atLevel (entries n*k) (segment n (step n)) k := by
  simp only [atLevel,segment,level_keep,Nat.cast_mul]
  rw [mul_right_comm,clear,one_mul]

theorem start (n m : ℕ) : atLevel m (segment n 0) 0 := by
  simp [atLevel,segment,level_keep]

theorem deadline (hn : 0 < n) (hr : Run n k B h) : k ≤ h * (B / (2 * denom n)) := by
  obtain ⟨x,hx,hf,ha,hb⟩ := hr
  have hh (t) (ht : t ≤ h) :
      ∀ j, atLevel (entries n*k) (x t) j → j ≤ t * (B / (2*denom n)) := by
    induction t with
    | zero =>
      intro j hj
      rw [hx] at hj
      have he : (0:ℝ) = j := by simpa [atLevel,segment,level_keep] using hj
      have hz : j = 0 := by exact_mod_cast he.symm
      simp [hz]
    | succ t ih =>
      intro j hj
      have hl := Nat.le_of_succ_le ht
      obtain ⟨i,hi⟩ := (ha t hl).position hn
      have he := (ha t hl).advance (ha _ ht) hi hj (hb t ht)
      rw [Nat.succ_mul]
      exact he.trans (Nat.add_le_add_right (ih hl i hi) _)
  exact hh h le_rfl k (by rw [hf]; exact finish n k)

end Mettapedia.Combinatorics.WitnessRigidity.DiagonalRepair
