import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesArray

/-!
# Assigning distinct cuts of a short circular interval
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

namespace Circle

variable {l s : ℕ}


def Inside (m a s x : ℕ) := (a ≤ x ∧ x < a+s) ∨ m+x < a+s

theorem inside_iff (x a : Fin m) :
    (x - a).val < s ↔ Inside m a.val s x.val := by
  unfold Inside
  rcases le_or_gt a x with h|h
  · rw [Fin.sub_val_of_le h]
    omega
  rw [Fin.val_sub,Nat.mod_eq_of_lt (by omega)]
  omega

def cut (m l a s : ℕ) := if a < l then a else a+s-m

theorem cut_lt (ha : a < m) (hover : ∃ x < l, Inside m a s x)
    (hmiss : l = s ∨ ∃ x < l, ¬ Inside m a s x) : cut m l a s < l := by
  obtain ⟨x,hx,he⟩ := hover
  unfold cut
  split
  · assumption
  rcases hmiss with h|⟨y,hy,hn⟩ <;> unfold Inside at * <;> omega

theorem cut_wrap (hover : ∃ x < l, Inside m a s x) (h : l ≤ a) : m < a+s := by
  obtain ⟨x,hx,he⟩ := hover
  unfold Inside at he
  omega

theorem cut_nested (h₁ : a < m) (h₂ : b < m) (hs : s ≤ t) (ht : 2*t ≤ m)
    (haa : ∃ x < l, Inside m a s x) (hbb : ∃ x < l, Inside m b t x)
    (hov : ∃ x < m, Inside m a s x ∧ Inside m b t x)
    (hc : cut m l a s = cut m l b t) :
    (s = t → a = b) ∧ (∀ x < m, Inside m a s x → Inside m b t x) := by
  have ha := cut_wrap haa
  have hb := cut_wrap hbb
  obtain ⟨y,hy,hy',hy''⟩ := hov
  unfold cut at hc
  unfold Inside at hy' hy'' ⊢
  constructor
  · intro
    split_ifs at hc <;> omega
  intro x hx hh
  split_ifs at hc <;> omega

end Circle

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
