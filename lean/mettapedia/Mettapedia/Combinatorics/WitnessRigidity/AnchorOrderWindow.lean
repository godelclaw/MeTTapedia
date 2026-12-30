import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderAvoidance

/-!
# Bounding the odd correction by a short asymmetric rectangle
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

namespace Sieve

variable {S : Finset ℕ} {r p A B D W : ℕ}

theorem candidate (hl : 0 < l) (hlt : l < t) (hz : z.Prime) (hz' : z < H)
    (hd : ¬ z ∣ H) (hc : (2*t-l).Coprime (t*H-z)) :
    defect t H ≤ l*z := by
  apply best
  refine .inr ⟨l,hlt,z,hz',hl,hz.pos,rfl,?_⟩
  have ha := Nat.le_mul_of_pos_left H (by omega : 0 < t)
  have he : (t-l)*H+z+(t*H-z) = (2*t-l)*H := by
    rw [show 2*t-l = t-l+t by omega,add_mul]
    omega
  rw [← Nat.coprime_add_self_left,he,Nat.coprime_mul_iff_left]
  refine ⟨hc,?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have hu := hx.trans (dvd_mul_left _ t)
  have hh := Nat.dvd_sub hu hy
  rw [show t*H-(t*H-z) = z by omega] at hh
  exact hd (((Nat.prime_dvd_prime_iff_eq hp hz).mp hh) ▸ hx)

theorem rectangle (ht : 2 ≤ t) (hH : 2 ≤ H) (ha : 2*t ≤ 2^D) (hb : H ≤ 2^D)
    (hr : m+1 ≤ r) (hy : Y ≤ 2^m) (hp : 0 < Y)
    (hc : 6*Y+2*r*D < r*Y.primeCounting) : defect t H ≤ width r * Y := by
  by_cases hw : t ≤ width r
  · exact (le_size _ _).trans (hw.trans (Nat.le_mul_of_pos_right _ hp))
  by_cases hh : H ≤ Y
  · exact (le_height ht hH).trans (hh.trans (Nat.le_mul_of_pos_left _ (width_pos (by omega))))
  have h₀ : 0 < H := by omega
  have hu := Nat.le_mul_of_pos_left H (by omega : 0 < t)
  have hs : Y ≤ t*H-1 := by omega
  have hm := columns_large h₀ hb hs
  have hx : 6*Y+r*D < r*(columns (t*H-1) H Y).card := by
    linarith [Nat.mul_le_mul_left r hm]
  obtain ⟨i,hi,j,hj,hij⟩ := avoid (by omega : width r ≤ 2*t-1)
    (by omega : 2*t-1 ≤ 2^D) hs hr hy (columns_inside h₀ hs) hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
  obtain ⟨hl,hh',hd⟩ := (mem_available h₀).mp hz
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hi).1
  let l := 2*t-i
  have hv : 0 < l := by unfold l; omega
  have he : l ≤ width r := by unfold l; omega
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t*H)] at hij
  have h' : (2*t-l).Coprime (t*H-z) := by
    rw [show 2*t-l = i by unfold l; omega]
    exact hij
  exact (candidate hv (by omega) hh' (by omega) hd h').trans (Nat.mul_le_mul he hl)

end Sieve

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
