import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSaturation

/-!
# Exact worst first failure for every even alphabet of size at least four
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

theorem neighbors (hm : 3 ≤ m) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 2 ∧ (m-s).Coprime (m+s) := by
  by_cases hh : m%2 = 0
  · have hc : (m-1).Coprime 2 := Nat.coprime_two_right.mpr ⟨(m-1)/2,by omega⟩
    exact ⟨1,by omega,by omega,by
      rw [show m+1 = m-1+2 by omega,Nat.coprime_self_add_right]
      exact hc⟩
  have hc : (m-2).Coprime 2 := Nat.coprime_two_right.mpr ⟨(m-2)/2,by omega⟩
  refine ⟨2,by omega,le_rfl,?_⟩
  rw [show m+2 = m-2+2^2 by omega,Nat.coprime_self_add_right]
  exact hc.pow_right 2

theorem even_example (ht : 2 ≤ t) (hH : 2 ≤ H) : Example (2*t) H (cutoff (2*t) H) := by
  have h : 4 ≤ t*H := Nat.mul_le_mul ht hH
  obtain ⟨s,hs,hh,hc⟩ := neighbors (by omega : 3 ≤ t*H)
  have he : cutoff (2*t) H = 2*(t+1)*(t*H) := by
    have hu : (2*t+1)^2/2 = 2*(t+1)*t := by ring_nf; omega
    rw [cutoff,hu,mul_assoc]
  refine saturated (l := 1) (s := s) (by omega) ht (show 2 ≤ t+1 by omega)
    (by omega) (by omega) (by omega) (by omega) hc (by omega) (by omega)
    (by omega) (by rw [Nat.add_sub_cancel]) ?_ ?_
  · rw [he,add_comm 1 t]
    rw [← mul_add,show t*H+s+(t*H-s) = 2*(t*H) by omega]
    ring
  rw [he,add_comm 1 t]
  exact lt_mul_of_one_lt_right (by positivity) (by omega)

theorem even_strict (ht : 2 ≤ t) (hH : 2 ≤ H) :
    Strict (2*t) H (cutoff (2*t) H) :=
  (even_example ht hH).strict hH

theorem even (ht : 2 ≤ t) (hH : 0 < H) : Optimal (2*t) H (cutoff (2*t) H) := by
  rcases (show 1 ≤ H from hH).eq_or_lt with he|hl
  · subst H
    exact unit_height (by omega)
  exact ⟨(even_strict ht hl).full.necessary,sufficient hH⟩

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
