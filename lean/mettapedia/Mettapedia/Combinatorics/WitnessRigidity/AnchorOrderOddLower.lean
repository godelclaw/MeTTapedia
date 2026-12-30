import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderOddUpper

/-!
# Attaining the odd correction by almost saturated prices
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

theorem terminal (ht : 2 ≤ t) (hh : 2 ≤ H) (he : defect t H = t) :
    Example (2*t-1) H (horizonOdd t H) := by
  let G : Paths := ⟨0,t,t,ht,ht,by omega⟩
  have ha : 4 ≤ t*H := Nat.mul_le_mul ht hh
  have hc : (t*H-1).Coprime (t*H) :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  have hu : |-((t*H-1:ℕ):ℤ)-0| = ((t*H-1:ℕ):ℤ) := by simp
  have hw : |((t*H:ℕ):ℤ)-0| = ((G.b-G.l:ℕ):ℤ)*H := by simp [G]
  let v : G.Values H := ⟨-((t*H-1:ℕ):ℤ),t*H,0,by simp,by
    rw [hu]
    change _ ≤ (t:ℤ)*H
    exact_mod_cast Nat.sub_le (t*H) 1,by simpa only [Nat.cast_mul] using hw.le⟩
  have hs : Ends v := by
    refine ⟨by omega,?_,?_,?_,.inr ?_⟩
    · simpa only [Nat.cast_mul] using hw
    · change (t:ℤ)*H < |-((t*H-1:ℕ):ℤ)-0|+H
      rw [hu,← Nat.cast_mul]
      omega
    · change ((0:ℕ):ℤ)*H < |(0:ℤ)|+H
      simp
      omega
    change |(0:ℤ)| = ((0:ℕ):ℤ)*H
    simp
  refine ⟨G,v,t*H-1,t*H,by change t+t-1 = _; omega,
    ⟨by omega,by omega,by omega,hc,rfl,?_,?_⟩,?_,hs.near⟩
  · simp [v]
  · change horizonOdd t H = (0+t)*(t*H)+t*(t*H-1)
    rw [horizonOdd,he,zero_add,Nat.mul_sub,mul_one,show 2*t*t*H = 2*(t*(t*H)) by ring]
    have := Nat.le_mul_of_pos_left (t*H) (by omega : 0 < t)
    have := Nat.le_mul_of_pos_right t (by omega : 0 < H)
    omega
  change 2*(0+t) < _
  have := long_enough ht hh
  omega

theorem interior (ht : 2 ≤ t) (hh : 2 ≤ H) (hl : 0 < l) (hlt : l < t)
    (hz : z < H) (he : defect t H = l*z) (hc : ((t-l)*H+z).Coprime (t*H-z)) :
    Example (2*t-1) H (horizonOdd t H) := by
  have he' : (t-l)*H+l*H = t*H := by rw [← add_mul,Nat.sub_add_cancel hlt.le]
  have hx := Nat.le_mul_of_pos_left H hl
  have hy := Nat.le_mul_of_pos_left H (by omega : 0 < t-l)
  have hm := long_enough ht hh
  refine saturated (l := l) (s := l*H-z) (by omega) ht ht hlt (by omega)
    (by omega) (by omega) hc (by omega) (by omega) (by omega) (by omega) ?_ (by omega)
  have h := difference (l := l) (y := t-l) (u := (t-l)*H+z) (w := t*H-z) (v := 0)
    (t := t) (H := H) (z := z) (by omega) (by rw [add_mul]; omega) (by omega)
  rw [span,show l+(t-l) = t by omega,mul_zero,add_zero] at h
  rw [horizonOdd,he]
  omega

theorem odd_example (ht : 2 ≤ t) (hh : 2 ≤ H) :
    Example (2*t-1) H (horizonOdd t H) := by
  rcases attained t H with he|⟨l,hlt,z,hz,hl,_,he,hc⟩
  · exact terminal ht hh he
  exact interior ht hh hl hlt hz he hc

theorem odd_strict (ht : 2 ≤ t) (hh : 2 ≤ H) :
    Strict (2*t-1) H (horizonOdd t H) :=
  (odd_example ht hh).strict hh

theorem odd (ht : 2 ≤ t) (hh : 2 ≤ H) :
    Optimal (2*t-1) H (horizonOdd t H) :=
  ⟨(odd_strict ht hh).full.necessary,odd_sufficient ht hh⟩

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
