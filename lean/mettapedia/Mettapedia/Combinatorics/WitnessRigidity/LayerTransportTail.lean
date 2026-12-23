import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportGap

/-!
# Shorter lists on the upper part of the geometric progression
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


def freq (r l : ℕ) := if r ≤ l then 2^(l-r) else 0

def tail (n r : ℕ) (b : Bool) (x : World n) : ℝ :=
  if x.2.1 = b then (freq r x.1.val : ℝ) * (denom (n-r) : ℝ)⁻¹ else 0

variable {n r : ℕ}

theorem freq_sum (hr : r ≤ n) :
    ∑ i : Level n, (freq r i.val : ℝ) = 2^(n-r+1) - 1 := by
  induction r generalizing n with
  | zero => simpa [freq] using geometric n
  | succ r ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_succ,Fin.val_zero,Nat.succ_sub_succ_eq_sub]
      have h (x) : freq (r+1) (x+1) = freq r x := by simp [freq]
      simp only [h,show freq (r+1) 0 = 0 by simp [freq],Nat.cast_zero,zero_add]
      exact ih (by omega)

theorem tail_counts (n r : ℕ) (b : Bool) :
    Counts (denom (n-r)) (tail n r b) := by
  have hn : (0:ℝ) < denom (n-r) := by exact_mod_cast denom_pos _
  rintro ⟨l,c,x⟩
  by_cases he : c = b
  · exact ⟨freq r l.val,by simp [tail,he]; field_simp⟩
  exact ⟨0,by simp [tail,he]⟩

theorem tail_law (hr : r ≤ n) (b : Bool) : Law (tail n r b) := by
  have hn : (0:ℝ) < denom (n-r) := by exact_mod_cast denom_pos _
  refine ⟨fun z => by unfold tail; split <;> positivity,?_⟩
  have he := mul_inv_cancel₀ hn.ne'
  simp only [denom_cast,mul_inv_rev] at he
  cases b <;> simp [tail,Fintype.sum_prod_type,← Finset.mul_sum,← sum_mul,freq_sum hr,denom_cast]
    <;> linarith

theorem tail_apart (n r : ℕ) : Apart (tail n r false) (tail n r true) := by
  rintro ⟨l,b,x⟩
  cases b <;> simp [tail]

theorem tail_flat (n r : ℕ) : Flat (tail n r false) (tail n r true) := by
  intro l b x
  cases b <;> simp [change,tail]

theorem freq_step (r l : ℕ) :
    freq (r+1) (l+1) = 2 * freq (r+1) l + if l = r then 1 else 0 := by
  by_cases h : l = r
  · subst l; simp [freq]
  by_cases hh : r < l
  · have he : l+1-(r+1) = l-(r+1)+1 := by omega
    simp [freq,show r+1 ≤ l by omega,show r+1 ≤ l+1 by omega,h,he,pow_succ,mul_comm]
  simp [freq,h,show ¬r+1 ≤ l by omega,show ¬r+1 ≤ l+1 by omega]

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
