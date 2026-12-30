import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderCorrection

/-!
# The deficit of a cancellation on two balanced path lengths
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

theorem difference {v : ℕ} (hy : l+y = t) (ha : u+w+v = (t+y)*H) (hb : w+z = t*H) :
    span l t y u w + t*v + l*z = 2*t*t*H := by
  unfold span
  rw [hy]
  linarith [congrArg (fun a => t*a) ha,congrArg (fun a => l*a) hb,
    congrArg (fun a => a*t*H) hy]

theorem loss (ht : 2 ≤ t) (hh : 2 ≤ H) (hy : l+y = t)
    (hu : u ≤ (l+t)*H) (ha : u+w = (t+y)*H) (hb : w+z = t*H) (hc : u.Coprime w) :
    defect t H ≤ l*z := by
  have he : u = y*H+z := by rw [add_mul] at ha; omega
  have hz : 0 < z := by
    by_contra! h
    have hu' : H ∣ u := by rw [he,show z = 0 by omega,add_zero]; exact dvd_mul_left _ _
    have hw' : H ∣ w := by rw [show w = t*H by omega]; exact dvd_mul_left _ _
    have hd := Nat.dvd_gcd hu' hw'
    rw [hc.gcd_eq_one] at hd
    exact (by omega : H ≠ 1) (Nat.eq_one_of_dvd_one hd)
  have hl : 0 < l := by
    by_contra! h
    have h₀ : l = 0 := by omega
    rw [h₀,zero_add] at hu hy
    rw [hy] at he
    omega
  by_cases hlt : l < t
  · by_cases hH : z < H
    · apply best
      refine .inr ⟨l,hlt,z,hH,hl,hz,rfl,?_⟩
      rw [show t-l = y by omega,← he,show t*H-z = w by omega]
      exact hc
    exact (le_height ht hh).trans ((le_of_not_gt hH).trans (Nat.le_mul_of_pos_left _ hl))
  exact (le_size _ _).trans ((le_of_not_gt hlt).trans (Nat.le_mul_of_pos_right _ hz))

theorem balanced_bound (ht : 2 ≤ t) (hh : 2 ≤ H) (hy : l+y = t)
    (h : Shape n H l t y u w) : span l t y u w + defect t H ≤ 2*t*t*H := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h.both
  have hs := h.second
  rw [hy] at hs
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hs
  have he := difference hy hv.symm hz.symm
  rcases Nat.eq_zero_or_pos v with rfl|hp
  · rw [mul_zero,add_zero] at he
    rw [add_zero] at hv
    exact (Nat.add_le_add_left (loss ht hh hy h.first hv.symm hz.symm h.primitive) _).trans_eq he
  have := (le_size t H).trans (Nat.le_mul_of_pos_right t hp)
  omega

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
