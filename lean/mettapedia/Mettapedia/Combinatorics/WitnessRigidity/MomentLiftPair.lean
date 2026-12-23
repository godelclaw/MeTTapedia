import Mettapedia.Combinatorics.WitnessRigidity.MomentLiftSharp

/-!
# Closed form for the four-level law with no pair of covering histories
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open InspectionLift MomentPrice CompletionMoment
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ℕ} {g : Y → ℕ}
variable {s : Finset ℕ} {m k n r : ℕ} {u : ℕ → ℝ} {d : ℝ}
theorem four : levels m 2 = {m,0,1,2} := by
  ext i
  simp [levels]
  omega

theorem pair_coef (hm : 2 < m) :
    let a := coef (levels m 2) (Nat.cast : ℕ → ℝ)
    a 0 = -(1 / (2 * m : ℝ)) ∧ a 1 = 1 / (m - 1 : ℝ) ∧
    a 2 = -(1 / (2 * (m - 2) : ℝ)) ∧ a m = 1 / (m * (m - 1) * (m - 2) : ℝ) := by
  have h₀ : m ≠ 0 := by omega
  have h₁ : m ≠ 1 := by omega
  have h₂ : m ≠ 2 := by omega
  rw [four]
  have e0 : ({m,0,1,2} : Finset ℕ).erase 0 = {m,1,2} := by ext; simp; omega
  have e1 : ({m,0,1,2} : Finset ℕ).erase 1 = {m,0,2} := by ext; simp; omega
  have e2 : ({m,0,1,2} : Finset ℕ).erase 2 = {m,0,1} := by ext; simp; omega
  simp [coef,e0,e1,e2,h₀,h₁,h₂]
  rw [show (1:ℝ) - m = -((m:ℝ)-1) by ring,show (2:ℝ)-m = -((m:ℝ)-2) by ring]
  simp only [inv_neg]
  refine ⟨?_,?_,?_,?_⟩ <;> first | trivial | ring

theorem pair_price (hm : 2 < m) :
    ambiguity m 2 = (m - 2 : ℝ) / (2 * (m - 1)) := by
  have h : (2:ℝ) < m := by exact_mod_cast hm
  obtain ⟨h0,h1,h2,h3⟩ := pair_coef hm
  have hn : m ∉ ({0,1,2} : Finset ℕ) := by simp; omega
  have ha : (0 : ℝ) < m := by linarith
  have hb : (0 : ℝ) < m - 1 := by linarith
  have hc : (0 : ℝ) < m - 2 := by linarith
  have cn : MomentPrice.norm (levels m 2) Nat.cast = 1 / (m * (m - 1) * (m - 2) : ℝ) +
      (1 / (2 * m : ℝ) + (1 / (m - 1 : ℝ) + 1 / (2 * (m - 2) : ℝ))) := by
    unfold MomentPrice.norm
    rw [four,sum_insert hn,sum_insert (by decide),sum_insert (by decide),sum_singleton,
      ← four,h0,h1,h2,h3,abs_neg,abs_neg,abs_of_pos (by positivity),
      abs_of_pos (by positivity),abs_of_pos (by positivity),abs_of_pos (by positivity)]
  rw [ambiguity,acceptance (spec hm),ite_eq_left origin,h0,neg_neg,abs_div,
    abs_of_pos (positive (nat_inj _) ⟨0,origin⟩),abs_of_pos (by positivity),cn]
  field_simp
  ring

theorem pair (hm : 2 < m) :
    let a := (m - 2 : ℝ) / (2 * (m - 1))
    Attains m 2 {m,0,1,2} yes (m.choose 2) ((m-1).choose 2) a ∧
    ∀ n r d, Attains m 2 {m,0,1,2} yes n r d →
      d ≤ a ∧ (d = a → m.choose 2 ≤ n ∧ (m-1).choose 2 ≤ r) := by
  have hh := sharp hm
  rw [pair_price hm,four] at hh
  exact hh

theorem six :
    Attains 6 2 {6,0,1,2} yes 15 10 (2/5) ∧
    ∀ n r d, Attains 6 2 {6,0,1,2} yes n r d →
      d ≤ 2/5 ∧ (d = 2/5 → 15 ≤ n ∧ 10 ≤ r) := by
  have hh := pair (m := 6) (by decide)
  norm_num [show (6:ℕ).choose 2 = 15 by decide,show (5:ℕ).choose 2 = 10 by decide] at hh ⊢
  exact hh

end Mettapedia.Combinatorics.WitnessRigidity.MomentLift
