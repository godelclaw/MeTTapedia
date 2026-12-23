import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportLower

/-!
# Integral prices allow a strict one-unit rounding on uniform populations
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {X I : Type*} [Fintype I] [Fintype X]

theorem grid {c : I → X → X → ℝ} (hc : ∀ i, Integral (c i))
    {s t : Finset X} (hs : s.Nonempty) (hst : s.card = t.card) :
    ∃ z : ℤ, (s.card : ℝ) * saving c (uniform s) (uniform t) = z := by
  have hh : Integral (price c) := by
    intro x y
    choose z hz using fun i => hc i x y
    exact ⟨∑ i, z i,by simp [price,total,hz]⟩
  obtain ⟨z,hz⟩ := hh.value_grid hs hst
  choose v hv using fun i => (hc i).value_grid hs hst
  refine ⟨z - ∑ i, v i,?_⟩
  rw [saving_formula,mul_sub,mul_sum,hz]
  simp [hv]

theorem round_down {k r : ℕ} {x : ℝ}
    (h : (k : ℝ) * x ≤ (k-1 : ℝ) * (2 - 1 / size k r))
    (hz : ∃ z : ℤ, (size k r : ℝ) * x = z) :
    (size k r : ℝ) * x ≤ numerator k r := by
  obtain ⟨z,hz⟩ := hz
  have hn : (0:ℝ) < size k r := by unfold size; positivity
  have hh := mul_le_mul_of_nonneg_right h hn.le
  rw [mul_assoc,mul_comm x,hz,mul_assoc _ (2 - _),sub_mul 2,one_div,inv_mul_cancel₀ hn.ne'] at hh
  have he : (size k r : ℝ) = k*r+1 := by simp [size]
  rw [he] at hh
  rw [hz,numerator]
  by_contra! hbad
  have hu : ((k : ℤ) - 1) * (2*r) < z := by exact_mod_cast hbad
  have hl : ((k : ℝ) - 1) * (2*r) + 1 ≤ z := by exact_mod_cast (Int.add_one_le_of_lt hu)
  linarith [mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ k by positivity)]

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
