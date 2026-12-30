import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesAllowance

/-!
# Sublinear extra width preserves the leading worst-case term count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {s h c e : ℕ}

def paddingCost (s b c : ℕ) := s*b + (s+1)*(s.choose b*(s+c+1-b))

theorem enough_parts (hs : 0 < s) (ha : paddingCost s b c ≤ a) :
    ∃ h e : ℕ, s*h+s.choose b*(s+c+1-b)+e = a+(s+c+1) ∧ a+b ≤ (s+1)*h := by
  let p := s.choose b*(s+c+1-b)
  have hc : s*(b+p)+p ≤ a := by
    unfold paddingCost at ha
    change s*b+(s+1)*p ≤ a at ha
    rw [add_mul,one_mul] at ha
    rw [mul_add]
    omega
  let x := a+(s+c+1)-p
  have he : x+p = a+(s+c+1) := by unfold x; omega
  have hd : (b+p) ≤ x/s := (Nat.le_div_iff_mul_le hs).mpr
    (by rw [mul_comm]; omega)
  refine ⟨x/s,x%s,?_,?_⟩
  · have := Nat.mod_add_div x s
    omega
  rw [add_mul,one_mul]
  have := Nat.mod_add_div x s
  have := Nat.mod_lt x hs
  omega

theorem cost_scale (s b c : ℕ) : paddingCost s b c ≤ paddingCost s b 0 * (c+1) +
    (s+1)*s.choose b*c := by
  have hh : s+c+1-b ≤ s+0+1-b+c := by omega
  have hl := Nat.mul_le_mul_left (s+1) (Nat.mul_le_mul_left (s.choose b) hh)
  have he := Nat.le_mul_of_pos_right (paddingCost s b 0) (by omega : 0 < c+1)
  unfold paddingCost at *
  rw [mul_add,mul_add,← mul_assoc (s+1) _ c] at hl
  omega

theorem capped_lower {q : ℕ} (hb : 2 ≤ b) (hs : b ≤ s) (hq : q*b*b ≤ s+1)
    (ha : paddingCost s b c ≤ a) :
    ∃ (I : Type) (G : Finset (Finset I)), (∀ A ∈ G, A.card = a) ∧
      (q-1)*(a+b).choose b ≤ q*G.card ∧
      ∀ H, Agrees G H b → (∀ E ∈ H, E.card ≤ a+c) → G.card ≤ H.card := by
  obtain ⟨h,e,hu,hl⟩ := enough_parts (by omega : 0 < s) ha
  refine ⟨_,padded s b h c e,fun _ => padded_width hs hu,?_,?_⟩
  · rw [padded_card]
    exact choose_ratio (by omega) hs hq hl
  intro H he hw
  rw [padded_card]
  exact padded_lower hb hu he hw

theorem sublinear (hb : 2 ≤ b) (q : ℕ) :
    ∃ M : ℕ, ∀ a c : ℕ, M*(c+1) ≤ a →
      ∃ (I : Type) (G : Finset (Finset I)), (∀ A ∈ G, A.card = a) ∧
        ∀ H, Agrees G H b → (∀ E ∈ H, E.card ≤ a+c) →
          (q-1)*(a+b).choose b ≤ q*H.card := by
  let s := b+q*b*b
  refine ⟨paddingCost s b 0 + (s+1)*s.choose b,?_⟩
  intro a c ha
  have hh : paddingCost s b c ≤ a := by
    apply (cost_scale ..).trans
    rw [add_mul,mul_add ((s+1)*_)] at ha
    omega
  obtain ⟨I,G,hw,hg,hl⟩ := capped_lower hb (by unfold s; omega : b ≤ s)
    (by unfold s; omega : q*b*b ≤ s+1) hh
  exact ⟨I,G,hw,fun H he hc => hg.trans (Nat.mul_le_mul_left _ (hl _ he hc))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
