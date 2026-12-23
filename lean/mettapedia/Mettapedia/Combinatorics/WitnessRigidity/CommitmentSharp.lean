import Mettapedia.Combinatorics.WitnessRigidity.CommitmentShort

/-!
# Exact loss below the first complete uniform cycle
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
namespace Ring
variable {I : Type*} [Fintype I] [Nontrivial I] {m : ℕ} {j : I}
theorem lower (hm : 0 < m) (j : I) {r s : Fin (m+1) → ℝ} (hr : Law r) (hs : Law s)
    (he : Empirical m r s) :
    1 ≤ (m : ℝ) * (Fintype.card I * (1 - saving (share (reading m j)) r s)) := by
  by_contra! h
  obtain ⟨rfl,rfl⟩ := unique hs (resolve hr hs (separated hm j) he h)
  obtain ⟨n,hn,hk,hc,_⟩ := he
  obtain ⟨a,ha⟩ := hc 0
  have h₁ : (0:ℝ) < n := by positivity
  have h₂ : (n:ℝ) ≤ m := by exact_mod_cast hk
  simp [whole,uniform,mark] at ha
  have hm' : (0:ℝ) < (m:ℝ)+1 := by positivity
  rw [← div_eq_mul_inv,div_eq_iff hm'.ne'] at ha
  by_cases hz : a = 0
  · simp [hz] at ha
    omega
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast show 1 ≤ a by omega
  nlinarith

theorem sharp (hm : 1 < m) (j : I) :
    saving (share (reading m j)) (whole m) (whole m) = 1 ∧
    (m:ℝ) * (Fintype.card I *
      (1 - saving (share (reading m j)) (short m) (short m))) = 1 := by
  have hh : 0 < m := by omega
  have hp := short_law hh
  have hf := separated hh j
  refine ⟨(one_iff (whole_law _) (whole_law _) hf).mpr (agree m j),
    le_antisymm ?_ (lower hh j hp hp (short_lists hh))⟩
  rw [price_gap hp hp hf,sub_sub_cancel,
    sum_eq_single j (fun i _ h => idle hh h) (by simp),mul_left_comm]
  have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  exact (mul_le_mul_of_nonneg_left (shift_price hm j) hi.le).trans_eq
    (by rw [mul_div_cancel₀ _ hi.ne'])

end Ring

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
