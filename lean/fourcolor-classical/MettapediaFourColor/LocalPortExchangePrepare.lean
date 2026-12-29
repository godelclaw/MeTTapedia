import MettapediaFourColor.LocalPortExchangeNearest

/-!
# Preparing both openings without moving the defect
-/
namespace FourColor.Augment.Local.Port.Vertex.Exchange
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

open Dual.Moment
namespace Twin

variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y i j : W} {a b : Ink}
  {X Y : W → Prop}

def Prepare (G : SimpleGraph W) (x y : W) (p q : W → Ink) :=
  ∃ (S : W → Prop) (a : Ink), ¬ S x ∧ ¬ S y ∧ Sealed G p S a ∧ q = change p S a

abbrev Around (G : SimpleGraph W) (x y : W) := ReflTransGen (Prepare G x y)

theorem Prepare.keep (d : Defect G x y p) (e : Prepare G x y p q) :
    Defect G x y q := by
  obtain ⟨S,a,h,k,t,rfl⟩ := e
  refine ⟨by rw [untouched h,untouched k,d.1],?_⟩
  intro i j ij eq
  apply d.2 ij
  exact Classical.byContradiction fun ne => t.preserves ij ne eq

theorem Prepare.plan [Finite W] (d : Defect G x y p) (e : Prepare G x y p q)
    (side : i = x ∨ i = y) : Plan (erase G (· = i)) p q (fun _ => True) := by
  obtain ⟨S,a,h,k,t,rfl⟩ := e
  have tight : Sealed (erase G (· = i)) p S a := fun _ _ z => t z.2.2
  apply tight.plan
  rcases side with rfl|rfl
  · exact d.outside rfl fun _ _ => rfl
  exact (turn_defect d).outside rfl fun _ _ => rfl

theorem keep (d : Defect G x y p) (e : Around G x y p q) :
    Defect G x y q := by
  induction e with
  | refl => exact d
  | tail _ k ih => exact k.keep ih

theorem route [Finite W] (d : Defect G x y p) (e : Around G x y p q)
    (side : i = x ∨ i = y) : Route (erase G (· = i)) p q := by
  induction e with
  | refl => exact .refl
  | tail t k ih => exact ih.trans (k.plan (keep d t) side).route

def Exit (G : SimpleGraph W) (x y : W) (p : W → Ink) :=
  ∃ q, Around G x y p q ∧ ∃ a b, Shift.Basis a b ∧ ¬Collision G q x y a b

/-- All preliminary changes leave the same unique defect. At the last
stage the two plans agree on every vertex, including both endpoints. -/
theorem finish [Finite W] (d : Defect G x y p) (h : Exit G x y p) :
    ∃ r, Proper G r ∧ ∀ i, i = x ∨ i = y → Route (erase G (· = i)) p r := by
  obtain ⟨_,t,_,_,basis,pass⟩ := h
  obtain ⟨r,ok,L,R⟩ := common (keep d t) basis pass
  refine ⟨r,ok,fun i side => (route d t side).trans ?_⟩
  rcases side with rfl|rfl
  · exact L.route
  exact R.route

end Twin

end
end FourColor.Augment.Local.Port.Vertex.Exchange
