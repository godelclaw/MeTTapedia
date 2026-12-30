import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderPrimes

/-!
# A correction of size k with combined parameter at most k to the power 8k
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

namespace Fork

namespace Arithmetic

open Completion

variable {H L t l z x y u w : ℕ}

namespace Spectrum

variable {k s m M : ℕ}

namespace Bound

variable {P : ℕ → ℕ} {Y : ℕ}

theorem scale_bound (hk : 128 ≤ k) (hm : M ≤ (k^2)^k)
    (ht : t ≤ 2*M) (hh : H ≤ base k t*M) : 2*t*H ≤ k^(8*k) := by
  let B := k^k
  have hb : 16 ≤ B := by
    have := Nat.le_self_pow (by omega : k ≠ 0) k
    unfold B
    omega
  have hm' : M ≤ B^2 := by
    unfold B
    rw [← pow_mul,mul_comm k 2,pow_mul]
    exact hm
  have ht' : t ≤ 2*B^2 := by omega
  have he : H ≤ B*(2*(2*B^2))*B^2 := by
    refine hh.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le_pow k) ?_) hm')
    omega
  calc
    _ ≤ 2*(2*B^2)*(B*(2*(2*B^2))*B^2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ ht') he
    _ = 16*B^7 := by ring
    _ ≤ B*B^7 := Nat.mul_le_mul_right _ hb
    _ = _ := by rw [show 8*k = k*8 by ring,pow_mul]; change B*B^7 = B^8; ring

theorem small_example (hk : 128 ≤ k) :
    ∃ t H, k < t ∧ 2 ≤ H ∧ 2*t*H ≤ k^(8*k) ∧ defect t H = k := by
  obtain ⟨P,hP⟩ := labels hk
  obtain ⟨t,ht,hu,hv⟩ := hP.choose
  have h : Marked P k t := ⟨hP,ht,hu,hv⟩
  obtain ⟨H,hh,ha,he⟩ := h.height
  exact ⟨t,H,ht,hh,scale_bound hk hP.upper hu ha,he⟩

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
