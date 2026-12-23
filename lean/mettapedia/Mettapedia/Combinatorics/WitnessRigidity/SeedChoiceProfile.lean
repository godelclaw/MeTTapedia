import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceShort

/-!
# Exact aggregate costs on the true and false inputs
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
variable {I W J : Type*} {f : (I → Bool) → Bool} {p : W → Strategy I Bool}
variable [Fintype W] {a b : ℕ}
structure Profile (f : (I → Bool) → Bool) (p : W → Strategy I Bool) (a b : ℕ) : Prop where
  ok : Correct f p
  bound : ∀ x, total p x ≤ if f x then a else b
  yes : ∃ x, f x = true ∧ total p x = a
  no : ∃ x, f x = false ∧ total p x = b

theorem join_pair (h : Correct f p) (x y : I → Bool) :
    total (join p) (Sum.elim x y) = total p x + total p y + (if f x then total p y else 0) +
      (if f y then total p x else 0) := by
  exact join_total h (Sum.elim x y)

theorem grow (h : Profile f p a b) :
    Profile (nand f f) (join p) (a+2*b) (4*a) := by
  obtain ⟨x,hx,hx'⟩ := h.yes
  obtain ⟨y,hy,hy'⟩ := h.no
  refine ⟨join_ok h.ok,?_,⟨Sum.elim x y,?_,?_⟩,⟨Sum.elim x x,?_,?_⟩⟩
  · intro z
    have hl := h.bound (z ∘ Sum.inl)
    have hr := h.bound (z ∘ Sum.inr)
    rw [join_total h.ok,nand]
    cases he : f (z ∘ Sum.inl) <;> cases he' : f (z ∘ Sum.inr) <;>
      simp [he,he'] at * <;> omega
  · change (!(f x && f y)) = true
    simp [hy]
  · rw [join_pair h.ok,hx,hy,hx',hy']
    simp; omega
  · change (!(f x && f x)) = false
    simp [hx]
  rw [join_pair h.ok,hx,hx']
  simp; omega

def totals : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 => let z := totals n; (z.1 + 2*z.2, 4*z.1)

def largest (h : ℕ) := max (totals h).1 (totals h).2

theorem uniform {h : ℕ} (hp : Profile f p (totals h).1 (totals h).2) (x : I → Bool) :
    total p x ≤ largest h := by
  apply (hp.bound x).trans
  split
  · exact le_max_left ..
  exact le_max_right ..

end Mettapedia.Combinatorics.WitnessRigidity.SeedChoice
