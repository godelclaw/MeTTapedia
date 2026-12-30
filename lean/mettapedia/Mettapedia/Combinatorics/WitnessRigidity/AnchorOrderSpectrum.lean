import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderFactors

/-!
# Every positive integer occurs at arbitrarily large alphabet sizes and heights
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

theorem Base.exact (h : Base k s) (hH : 2 ≤ H) (hd : scale s k ∣ H)
    (hr : modulus s k ∣ s*s*H-1) : defect (s*s) H = k := by
  refine le_antisymm (unit_candidate h.square h.positive hH ((dvd_mul_left _ s).trans hd)) ?_
  by_contra! hlt
  have ht := h.square
  obtain he|⟨l,hl,z,_,hl',hz,he,hc⟩ := attained (s*s) H
  · omega
  rw [he] at hlt
  have h₁ := (Nat.le_mul_of_pos_right _ hz).trans_lt hlt
  have h₂ := (Nat.le_mul_of_pos_left _ hl').trans_lt hlt
  rcases (show 1 ≤ z from hz).eq_or_lt with he'|h'
  · subst z
    obtain ⟨hm,hf,_⟩ := h.factor_spec hl' h₁
    have hg : factor s l ∣ modulus s k := dvd_prod_of_mem _ (mem_Ico.mpr ⟨hl',h₁⟩)
    exact blocked hl.le (Nat.mul_pos (by omega) (by omega)) hm hf (hg.trans hr) hc
  exact multiple h' ((h.covers z hz h₂.le).trans ((dvd_mul_right _ _).trans hd)) hc

theorem Base.tall (h : Base k s) (m : ℕ) :
    ∃ H, m < H ∧ 2 ≤ H ∧ defect (s*s) H = k := by
  let M := modulus s k
  let B := scale s k
  have hm : 0 < M := h.pos
  have ht := h.square
  have hb : 0 < B := Nat.mul_pos (by have := h.room; omega) (by omega)
  obtain ⟨r,_,he⟩ := Nat.exists_mul_mod_eq_of_coprime 1 h.coprime hm.ne'
  let a := r+(m+2)*M
  have hu : m+2 ≤ a := (Nat.le_mul_of_pos_right _ hm).trans (Nat.le_add_left _ _)
  have hv := hu.trans (Nat.le_mul_of_pos_left a hb)
  refine ⟨B*a,by omega,by omega,h.exact (by omega) (dvd_mul_right _ _) ?_⟩
  have hd : (s*s*B)*a ≡ 1 [MOD M] := by
    unfold a
    rw [mul_add,← mul_assoc (s*s*scale s k) (m+2), Nat.add_mul_modulus_modEq_iff]
    exact he
  rw [← mul_assoc]
  exact hd.symm.dvd'

theorem unbounded (hk : 0 < k) (n : ℕ) :
    ∃ t, n < 2*t-1 ∧ 2 ≤ t ∧ ∀ m : ℕ, ∃ H, m < H ∧ 2 ≤ H ∧ defect t H = k := by
  let s := Nat.factorial (k+n+1)
  have hs : k+n+1 ≤ s := Nat.self_le_factorial _
  have hb : Base k s := ⟨hk,by omega,fun l hl he => Nat.dvd_factorial hl (by omega)⟩
  have := Nat.le_mul_of_pos_left s (by omega : 0 < s)
  exact ⟨s*s,by omega,by omega,hb.tall⟩

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
