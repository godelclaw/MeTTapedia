import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderSearch

/-!
# Congruence tests for the correction to the odd test length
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

theorem one_iff (hl : l ≤ t) (hh : 1 ≤ t*H) :
    ((t-l)*H+1).Coprime (t*H-1) ↔ (2*t-l).Coprime (t*H-1) := by
  have hc : H.Coprime (t*H-1) := by
    refine Nat.Coprime.of_dvd_left (dvd_mul_left _ t) ?_
    exact (Nat.coprime_self_sub_right hh).mpr (Nat.coprime_one_right _)
  have he : (t-l)*H+1+(t*H-1) = (2*t-l)*H := by
    rw [show 2*t-l = t-l+t by omega,add_mul]
    omega
  rw [← Nat.coprime_add_self_left,he,Nat.coprime_mul_iff_left]
  exact and_iff_left hc

theorem unit_candidate (ht : k < t) (hk : 0 < k) (hh : 2 ≤ H) (hd : 2*t-k ∣ H) :
    defect t H ≤ k := by
  have ha : 1 ≤ t*H := Nat.mul_pos (by omega) (by omega)
  apply best
  refine .inr ⟨k,ht,1,hh,hk,by decide,(mul_one k).symm,?_⟩
  rw [one_iff ht.le ha]
  exact Nat.Coprime.of_dvd_left (hd.trans (dvd_mul_left _ t))
    ((Nat.coprime_self_sub_right ha).mpr (Nat.coprime_one_right _))

theorem blocked (ht : l ≤ t) (hh : 1 ≤ t*H) (hm : 1 < m)
    (hd : m ∣ 2*t-l) (ha : m ∣ t*H-1) :
    ¬ ((t-l)*H+1).Coprime (t*H-1) := by
  rw [one_iff ht hh]
  intro hc
  have := Nat.dvd_gcd hd ha
  rw [hc.gcd_eq_one] at this
  exact hm.ne' (Nat.eq_one_of_dvd_one this)

theorem multiple (hz : 1 < z) (hd : z ∣ H) :
    ¬ ((t-l)*H+z).Coprime (t*H-z) := by
  intro hc
  have hm := Nat.dvd_gcd (dvd_add (hd.trans (dvd_mul_left _ (t-l))) (dvd_refl _))
    (Nat.dvd_sub (hd.trans (dvd_mul_left _ t)) (dvd_refl _))
  rw [hc.gcd_eq_one] at hm
  exact hz.ne' (Nat.eq_one_of_dvd_one hm)

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
