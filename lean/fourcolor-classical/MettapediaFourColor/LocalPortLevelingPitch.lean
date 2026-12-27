import MettapediaFourColor.LocalPortLevelingField

/-!
# Bounding every ordered prefix with one physical field
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

variable {I V : Type} {a b c : Colour} {G : SimpleGraph V} {C : Frame G I}
  {w v : Rails.Word I}

def val (a x : Colour) : ℤ := if x = a then 1 else 0

def diff (a b : Colour) (w : Rails.Word I) (i : Rails.Port I) : ℤ :=
  if i.1 then val a (w i) - val b (w i) else val b (w i) - val a (w i)

def active (a b : Colour) (w : Rails.Word I) (l : List (Rails.Port I)) :=
  l.filter fun i => decide (w i = a ∨ w i = b)

theorem read_diff (n : a ≠ b) (t : Rails.Port I → F2) (l : List (Rails.Port I)) :
    (l.map (diff a b (after a b w t))).sum =
      ((active a b w l).map fun i => sign (t i)).sum := by
  have u := (show ∀ x y z : Colour, ∀ s : Bool, ∀ d : F2, x ≠ y →
    (if s then val x (leanTo x y z s d) - val y (leanTo x y z s d)
     else val y (leanTo x y z s d) - val x (leanTo x y z s d)) =
        if z = x ∨ z = y then sign d else 0 by decide +kernel)
  induction l with
  | nil => simp [active]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [diff,after,u _ _ _ _ _ n,active,List.filter_cons]
    split <;> rename_i h <;> simp [h]

theorem untouched (a b : Colour) (x : c ≠ a) (y : c ≠ b)
    (w : Rails.Word I) (t : Rails.Port I → F2) (i : Rails.Port I) :
    after a b w t i = c ↔ w i = c :=
  (show ∀ p q z r : Colour, ∀ s : Bool, ∀ d : F2, z ≠ p → z ≠ q →
    (leanTo p q r s d = z ↔ r = z) by decide +kernel) _ _ _ _ _ _ x y

variable [Finite I] [Fintype V] [DecidableRel G.Adj]

theorem pitch (g : Geometry G) (s : Supplies C w) (n : a ≠ b)
    (x : c ≠ a) (y : c ≠ b)
    (l : List (Rails.Port I)) (p : l.Nodup) (all : ∀ i, i ∈ l) :
    ∃ v, Supplies C v ∧ (∀ i, v i = c ↔ w i = c) ∧
      ∀ o r, l = o ++ r → -1 ≤ (o.map (diff a b v)).sum ∧ (o.map (diff a b v)).sum ≤ 3 := by
  classical
  obtain ⟨f,h,e⟩ := s
  let L := active a b w l
  let tag := names C f a b
  let d := tally L tag (before a b w)
  have sup : Enough L tag d := fun _ q => unused q
  have nd : L.Nodup := p.filter _
  have mem : ∀ i, i ∈ L ↔ InPair a b w i := by
    intro i
    simp [L,active,InPair,all i]
  obtain ⟨t,z,q⟩ := flatten L tag d 0 nd (even g h e n nd mem) sup (.inl rfl)
  refine ⟨_,realize g h e nd mem q,untouched _ _ x y _ _,?_⟩
  intro o r step
  rw [read_diff n]
  have sub : L = active a b w o ++ active a b w r := by simp [L,active,step]
  have u := z (active a b w o).length
  simpa only [sub,List.take_left,zero_add] using u

end Leveling

end
end FourColor.Augment.Local.Port.Height
