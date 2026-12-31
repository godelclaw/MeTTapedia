import MettapediaFourColor.LocalDoorMoves

/-!
# Even walks force two possible cap geometries

The internal graph may be infinite and the even walk may revisit a vertex.
Only the two ends of the walk have to be distinct. In an embedded strip
it suffices to take the walk straight down the middle.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {G : SimpleGraph V} {s t : V}

inductive Even (G : SimpleGraph V) (s : V) : V → Prop
  | here : Even G s s
  | push {i j k} : Even G s i → G.Adj i j → G.Adj j k → Even G s k

inductive Place (V : Type) where
  | left
  | right
  | peg (i : V)

open Place

/-- All edges to the two rails and the four connectors are required. -/
def Band (G : SimpleGraph V) (s t : V) : Panel (Place V) := fun x y a b p =>
  p left ≠ x ∧ p left ≠ a ∧ p right ≠ y ∧ p right ≠ b ∧
  p (peg s) ≠ a ∧ p (peg s) ≠ b ∧ p (peg t) ≠ x ∧ p (peg t) ≠ y ∧
  (∀ i, p left ≠ p (peg i) ∧ p right ≠ p (peg i)) ∧
  ∀ ⦃i j⦄, G.Adj i j → p (peg i) ≠ p (peg j)

theorem band_stable (G : SimpleGraph V) (s t : V) : Stable (Band G s t) := by
  intro σ x y a b p h
  simpa only [Band,Function.comp_apply,ne_eq,σ.injective.eq_iff] using h

private theorem two_step (l r a b c : C) (d : l ≠ r) (ha : l ≠ a ∧ r ≠ a)
    (hb : l ≠ b ∧ r ≠ b) (hc : l ≠ c ∧ r ≠ c) (ab : a ≠ b) (bc : b ≠ c) : a = c := by
  unfold C at *
  omega

variable {p : Place V → C}

theorem even_end {x y a b : C} (h : Band G s t x y a b p) (e : Even G s t)
    (d : p left ≠ p right) : p (peg s) = p (peg t) := by
  obtain ⟨_,_,_,_,_,_,ht,kt,r,w⟩ := h
  clear ht kt
  induction e with
  | here => rfl
  | @push i j k _ h₁ h₂ ih =>
    exact ih.trans (two_step _ _ _ _ _ d (r i) (r j) (r k) (w h₁) (w h₂))

theorem types (e : Even G s t) (h : Band G s t 0 0 1 2 p) :
    (p left = 2 ∧ p right = 1 ∧ p (peg s) = 3 ∧ p (peg t) = 3 ∧
      ∀ i, p (peg i) = 0 ∨ p (peg i) = 3) ∨
    (p left = 3 ∧ p right = 3 ∧ p (peg s) = 0 ∧
      (p (peg t) = 1 ∨ p (peg t) = 2) ∧ ∀ i, p (peg i) ≠ 3) := by
  have eq := even_end h e
  obtain ⟨h₁,h₂,h₃,h₄,a,b,c,_,r,_⟩ := h
  have z := r s
  have u := r t
  unfold C at *
  by_cases d : p left = p right
  · have l : p left = 3 := by omega
    right
    refine ⟨l,d.symm.trans l,by omega,by omega,?_⟩
    exact fun i hh => (r i).1 (l.trans hh.symm)
  · have st := eq d
    left
    refine ⟨by omega,by omega,by omega,by omega,fun i => ?_⟩
    have := r i
    omega

end FourColor.Augment.Local.Port.Door
