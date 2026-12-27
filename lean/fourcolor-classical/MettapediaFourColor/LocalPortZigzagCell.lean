import MettapediaFourColor.LocalPortShoreSupply

/-!
# An alternating ring moves a colour along the sockets
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

abbrev Colour := Fin 3
abbrev Ribbon := List Colour

/-- Each pair of vertices shares its third colour. The other two
edges at the second vertex get the same two colours as at the first. -/
def Cell (a x y b : Colour) :=
  a ≠ x ∧ ((y = x ∧ b = a) ∨ (y = a ∧ b = x))

theorem cell_iff (a x y b : Colour) :
    Cell a x y b ↔ ∃ z, Rails.triple a x z ∧ Rails.triple y b z :=
  (show ∀ d e f h, Cell d e f h ↔ ∃ z, Rails.triple d e z ∧ Rails.triple f h z by
    unfold Cell Rails.triple; decide +kernel) a x y b

inductive Line : Colour → Colour → Ribbon → Ribbon → Prop
  | nil (a) : Line a a [] []
  | step {a b d x y l r} (c : Cell a x y b) (t : Line b d l r) :
      Line a d (x :: l) (y :: r)

def Row (l r : Ribbon) := ∃ a, Line a a l r

def Rich (l : Ribbon) := ∀ c : Colour, c ∈ l

variable {a b c d x y : Colour} {l r s t : Ribbon}

theorem Line.perm (h : Line a b l r) : (a :: l).Perm (b :: r) := by
  induction h with
  | nil => exact .refl _
  | @step i j u v w p q z _ ih =>
    rcases z.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (List.Perm.swap _ _ _).trans ((ih.cons _).trans (.swap _ _ _))
    exact (ih.cons _).trans (.swap _ _ _)

theorem Row.perm (h : Row l r) : l.Perm r := by
  obtain ⟨_,u⟩ := h
  exact u.perm.cons_inv

theorem Line.append (h : Line a b l r) (u : Line b c s t) :
    Line a c (l ++ s) (r ++ t) := by
  induction h with
  | nil => exact u
  | step z _ ih => exact .step z (ih u)

theorem Line.split (h : Line a c (l ++ s) r) :
    ∃ b p q, r = p ++ q ∧ Line a b l p ∧ Line b c s q := by
  induction l generalizing a r with
  | nil => exact ⟨_,[],r,rfl,.nil _,h⟩
  | cons x l ih =>
    cases h with
    | step z u =>
      obtain ⟨b,p,q,rfl,v,w⟩ := ih u
      exact ⟨b,_ :: p,q,rfl,.step z v,w⟩

theorem Row.rotate (h : Row l r) (n : ℕ) :
    Row (l.rotate n) (r.rotate n) := by
  induction n generalizing l r with
  | zero => simpa
  | succ n ih =>
    obtain ⟨a,u⟩ := h
    cases u with
    | nil => exact ⟨_,.nil a⟩
    | @step a b _ x y l r v w =>
      rw [List.rotate_cons_succ,List.rotate_cons_succ]
      exact ih ⟨b,w.append (.step v (.nil _))⟩

end Zigzag

end
end FourColor.Augment.Local.Port.Height
