import Mettapedia.Combinatorics.WitnessRigidity.SignedSearchFormula

/-!
# Preservation of separation in both directions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
open Finset
open scoped Classical

variable {X Y L J : Type*}

noncomputable section

namespace Formula

variable {I : Type*}

theorem separate (k : L → I) (t : Tree X Y L) (P : X → Prop) (Q : Y → Prop)
    (u : X → I → Prop) (v : Y → I → Prop)
    (h : ∀ x, P x → ∀ y, Q y → u x (k (t.output x y)) ∧ ¬v y (k (t.output x y))) :
    (∀ x, P x → (fromTree k t P Q).val (u x)) ∧
    (∀ y, Q y → ¬(fromTree k t P Q).val (v y)) := by
  induction t generalizing P Q with
  | leaf l =>
    constructor
    · intro x hx
      rw [fromTree,ite_eq_left (show ∃ x, P x from ⟨x,hx⟩)]
      split
      · next e =>
        obtain ⟨y,hy⟩ := e
        exact (h x hx y hy).1
      · rfl
    · intro y hy
      rw [fromTree]
      split
      · next e =>
        obtain ⟨x,hx⟩ := e
        rw [ite_eq_left (show ∃ y, Q y from ⟨y,hy⟩)]
        exact (h x hx y hy).2
      · simp [val]
  | left p a b ha hb =>
    have l := ha (fun x => P x ∧ p x) Q fun x hx y hy => by
      simpa only [Tree.output,ite_eq_left hx.2] using h x hx.1 y hy
    have r := hb (fun x => P x ∧ ¬p x) Q fun x hx y hy => by
      simpa only [Tree.output,ite_eq_right hx.2] using h x hx.1 y hy
    constructor
    · intro x hx
      by_cases e : p x
      · exact Or.inl (l.1 x ⟨hx,e⟩)
      · exact Or.inr (r.1 x ⟨hx,e⟩)
    · exact fun y hy => not_or.mpr ⟨l.2 y hy,r.2 y hy⟩
  | right p a b ha hb =>
    have l := ha P (fun y => Q y ∧ p y) fun x hx y hy => by
      simpa only [Tree.output,ite_eq_left hy.2] using h x hx y hy.1
    have r := hb P (fun y => Q y ∧ ¬p y) fun x hx y hy => by
      simpa only [Tree.output,ite_eq_right hy.2] using h x hx y hy.1
    constructor
    · exact fun x hx => ⟨l.1 x hx,r.1 x hx⟩
    · intro y hy e
      by_cases g : p y
      · exact l.2 y ⟨hy,g⟩ e.1
      · exact r.2 y ⟨hy,g⟩ e.2

theorem protocol (d : I → L) (l : L) (u : X → I → Prop) (v : Y → I → Prop)
    (S : L → X → Y → Prop) (legal : ∀ i x y, u x i → ¬v y i → S (d i) x y)
    (a : Formula I) (x : X) (y : Y) (hx : a.val (u x)) (hy : ¬a.val (v y)) :
    S ((toTree d l u v a).output x y) x y := by
  induction a with
  | bit i => exact legal i x y hx hy
  | const _ => exact (hy hx).elim
  | join a b ha hb =>
    rw [toTree,Tree.output]
    rw [val] at hx hy
    split
    · next e => exact ha e (fun h => hy (.inl h))
    · next e => exact hb (hx.resolve_left e) (fun h => hy (.inr h))
  | meet a b ha hb =>
    rw [toTree,Tree.output]
    rw [val] at hx hy
    split
    · next e => exact ha hx.1 e
    · next e => exact hb hx.2 (fun h => hy ⟨not_not.mp e,h⟩)

end Formula

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedSearch
