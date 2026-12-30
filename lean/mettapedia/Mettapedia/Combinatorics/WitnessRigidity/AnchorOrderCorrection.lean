import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderEven

/-!
# An arithmetic correction for odd alphabets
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

def Candidate (t H d : ℕ) :=
  d = t ∨ ∃ l < t, ∃ z < H, 0 < l ∧ 0 < z ∧ d = l*z ∧
    ((t-l)*H+z).Coprime (t*H-z)

theorem available (t H : ℕ) : ∃ d, Candidate t H d := ⟨t,.inl rfl⟩

def defect (t H : ℕ) := Nat.find (available t H)
def horizonOdd (t H : ℕ) := 2*t*t*H - defect t H

theorem attained (t H : ℕ) : Candidate t H (defect t H) := Nat.find_spec (available t H)

theorem best {d : ℕ} (h : Candidate t H d) : defect t H ≤ d :=
  Nat.find_min' (available t H) h

theorem le_size (t H : ℕ) : defect t H ≤ t := best (.inl rfl)

theorem defect_pos (ht : 0 < t) (H : ℕ) : 0 < defect t H := by
  rcases attained t H with he|⟨l,_,z,_,hl,hz,he,_⟩
  · exact he.symm ▸ ht
  rw [he]
  exact Nat.mul_pos hl hz

theorem near_half (hh : 3 ≤ H) :
    ∃ z : ℕ, 0 < z ∧ 2*z < H ∧
      (H = 2*z+1 ∨ (z%2 = 1 ∧ (H = 2*z+2 ∨ H = 2*z+4))) := by
  rcases (show H%4 = 0 ∨ H%4 = 2 ∨ H%2 = 1 by omega) with h|h|h
  · exact ⟨H/2-1,by omega,by omega,by omega⟩
  · exact ⟨H/2-2,by omega,by omega,by omega⟩
  exact ⟨H/2,by omega,by omega,by omega⟩

theorem center (ht : 2 ≤ t) (hh : 3 ≤ H) : 2 * defect t H < H := by
  obtain ⟨z,hz,hz',hc⟩ := near_half hh
  suffices hh : defect t H ≤ z by omega
  apply best
  refine .inr ⟨1,ht,z,by omega,by omega,hz,(one_mul _).symm,?_⟩
  let k := (t-1)*H+z
  have he : (t-1)*H + H = t*H := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ t)]
  change k.Coprime (t*H-z)
  rcases hc with h|⟨h,h'⟩
  · rw [show t*H-z = k+1 by unfold k; omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have ho : k.Coprime 2 := by
    have hm : H%2 = 0 := by omega
    have hd : ((t-1)*H)%2 = 0 := by rw [Nat.mul_mod,hm]; simp
    exact Nat.coprime_two_right.mpr ⟨k/2,by unfold k; omega⟩
  rcases h' with h'|h'
  · rw [show t*H-z = k+2 by unfold k; omega,Nat.coprime_self_add_right]
    exact ho
  rw [show t*H-z = k+2^2 by unfold k; omega,Nat.coprime_self_add_right]
  exact ho.pow_right 2

theorem le_height (ht : 2 ≤ t) (hh : 2 ≤ H) : defect t H ≤ H := by
  rcases hh.eq_or_lt with he|h
  · subst H
    rcases ht.eq_or_lt with he|h
    · exact (le_size _ _).trans_eq he.symm
    apply best
    refine .inr ⟨2,h,1,by decide,by decide,by decide,rfl,?_⟩
    rw [show t*2-1 = (t-2)*2+1+2 by omega,Nat.coprime_self_add_right]
    exact Nat.coprime_two_right.mpr ⟨t-2,by omega⟩
  have := center ht h
  omega

end Arithmetic

end Fork

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
