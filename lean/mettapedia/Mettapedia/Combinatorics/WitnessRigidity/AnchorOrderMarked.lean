import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderLabels

/-!
# Controlling the size of the price height while realizing a prescribed correction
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

def base (k t : ℕ) := k.factorial * (2*t-k)

structure Marked (P : ℕ → ℕ) (k t : ℕ) : Prop extends Labels k P where
  lower : k < t
  ceiling : t ≤ 2*total P k
  residue : ∀ i ∈ Ico 1 k, P i ∣ 2*t-i

theorem Marked.coprime (h : Marked P k t) :
    (t*base k t).Coprime (total P k) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i hi
  have hp := h.prime i hi
  have hd := h.large i hi
  have he := h.residue i hi
  have ht := h.lower
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have hc : (P i).Coprime t := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hm
    have hh := Nat.dvd_sub (hm.trans (dvd_mul_left _ 2)) he
    rw [show 2*t-(2*t-i) = i by omega] at hh
    have := Nat.le_of_dvd hl hh
    omega
  have hs : (P i).Coprime k.factorial := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have hb : (P i).Coprime (2*t-k) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hm
    have hh := Nat.dvd_sub he hm
    rw [show 2*t-i-(2*t-k) = k-i by omega] at hh
    have := Nat.le_of_dvd (by omega : 0 < k-i) hh
    omega
  exact (hc.mul_right (hs.mul_right hb)).symm

theorem Marked.exact (h : Marked P k t) (hH : 2 ≤ H) (hd : base k t ∣ H)
    (hr : total P k ∣ t*H-1) : defect t H = k := by
  have ht := h.lower
  have hk := h.size
  refine le_antisymm (unit_candidate ht (by omega) hH ((dvd_mul_left _ _).trans hd)) ?_
  by_contra! hlt
  obtain he|⟨l,hl,z,_,hl',hz,he,hc⟩ := attained t H
  · omega
  rw [he] at hlt
  have h₁ := (Nat.le_mul_of_pos_right _ hz).trans_lt hlt
  have h₂ := (Nat.le_mul_of_pos_left _ hl').trans_lt hlt
  rcases (show 1 ≤ z from hz).eq_or_lt with he'|h'
  · subst z
    have hi : l ∈ Ico 1 k := mem_Ico.mpr ⟨hl',h₁⟩
    have hg : P l ∣ total P k := dvd_prod_of_mem _ hi
    exact blocked hl.le (Nat.mul_pos (by omega) (by omega)) (h.prime l hi).one_lt
      (h.residue l hi) (hg.trans hr) hc
  exact multiple h' ((Nat.dvd_factorial hz h₂.le).trans ((dvd_mul_right _ _).trans hd)) hc

theorem Marked.height (h : Marked P k t) :
    ∃ H, 2 ≤ H ∧ H ≤ base k t * total P k ∧ defect t H = k := by
  have hk := h.size
  have ht := h.lower
  have hm := h.above
  have hb : 2 ≤ base k t := by
    have := Nat.le_mul_of_pos_left (2*t-k) (Nat.factorial_pos k)
    unfold base
    omega
  obtain ⟨r,hr,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime h.coprime (by omega)
  have hp : 0 < r := by
    by_contra! hz
    simp [show r = 0 by omega] at he
  have hh := hb.trans (Nat.le_mul_of_pos_right (base k t) hp)
  refine ⟨_,hh,Nat.mul_le_mul_left _ hr.le,h.exact hh (dvd_mul_right _ _) ?_⟩
  rw [← mul_assoc]
  have hv : t*base k t*r ≡ 1 [MOD total P k] := he.trans (Nat.mod_eq_of_lt (by omega)).symm
  exact hv.symm.dvd'

end Bound

end Spectrum

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
