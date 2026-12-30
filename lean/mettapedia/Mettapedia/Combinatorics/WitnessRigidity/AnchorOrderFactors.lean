import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderResidue

/-!
# Independent congruence obstructions to every smaller correction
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

structure Base (k s : ℕ) : Prop where
  positive : 0 < k
  room : k < s
  covers : ∀ l, 0 < l → l ≤ k → l ∣ s

def factor (s l : ℕ) := 2*(s/l)*s-1
def modulus (s k : ℕ) := ∏ l ∈ Ico 1 k, factor s l
def scale (s k : ℕ) := s*(2*(s*s)-k)

theorem Base.square (h : Base k s) : k < s*s :=
  h.room.trans_le (Nat.le_mul_of_pos_left _ (h.positive.trans h.room))

theorem Base.factor_spec (h : Base k s) (hl : 1 ≤ l) (hk : l < k) :
    1 < factor s l ∧ factor s l ∣ 2*(s*s)-l ∧ (factor s l).Coprime s := by
  have h₀ : 2 ≤ s := by have := h.positive; have := h.room; omega
  have hl' : 1 ≤ s/l := Nat.div_pos (hk.trans h.room).le hl
  have ha : 4 ≤ 2*(s/l)*s := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl') h₀
    omega
  unfold factor
  refine ⟨by omega,?_,?_⟩
  · have hh : l*(2*(s/l)*s-1) = 2*(s*s)-l := by
      rw [Nat.mul_sub,mul_one,show l*(2*(s/l)*s) = 2*(l*(s/l)*s) by ring,
        Nat.mul_div_cancel' (h.covers l hl hk.le)]
    rw [← hh]
    exact dvd_mul_left _ _
  exact Nat.Coprime.of_dvd_right (dvd_mul_left _ _)
    ((Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _))

theorem Base.separate (h : Base k s) (hl : 1 ≤ l) (hk : l < k) :
    (factor s l).Coprime (2*(s*s)-k) := by
  obtain ⟨_,hd,hc⟩ := h.factor_spec hl hk
  let g := Nat.gcd (factor s l) (2*(s*s)-k)
  have he : g ∣ factor s l := Nat.gcd_dvd_left _ _
  have hx : g ∣ 2*(s*s)-k := Nat.gcd_dvd_right _ _
  have hg := Nat.dvd_sub (he.trans hd) hx
  have hs := h.square
  rw [show 2*(s*s)-l-(2*(s*s)-k) = k-l by omega] at hg
  have hb : g ∣ s := hg.trans (h.covers _ (by omega) (by omega))
  have hh := Nat.dvd_gcd he hb
  rw [hc.gcd_eq_one] at hh
  exact Nat.eq_one_of_dvd_one hh

theorem Base.pos (h : Base k s) : 0 < modulus s k := by
  apply prod_pos
  intro l hl
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hl
  exact (h.factor_spec h₁ h₂).1.trans' (by decide)

theorem Base.coprime (h : Base k s) :
    (s*s*scale s k).Coprime (modulus s k) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro l hl
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hl
  have hc := (h.factor_spec h₁ h₂).2.2.symm
  exact (hc.mul_left hc).mul_left (hc.mul_left (h.separate h₁ h₂).symm)

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
