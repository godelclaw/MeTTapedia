import MettapediaFourColor.LocalPortJunctionLink

/-!
# What a contact requires of its component

Start with any common vertex bit on the interior. Two contacts
require the same change if and only if their adjusted side bits
are different. This compares contacts on the same component only.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {S : U → Prop} {x y z w : U}
  {a c : U → F2} {t : U → U → F2}

def Extends (H : SimpleGraph U) (S : U → Prop) (a c : U → F2) :=
  Bit H c ∧ ∀ x, S x → c x = a x

def Agrees (H : SimpleGraph U) (S : U → Prop) (a c : U → F2) :=
  ∀ ⦃x y w z⦄, Contact H S x y → Contact H S w z → (rest H S).Reachable y z →
    a x + c y = a w + c z

theorem transport (net : Network H S t) (ok : Bit (rest H S) c)
    (e : Contact H S x y) (f : Contact H S w z)
    (diff : Different x y w z) (path : (rest H S).Reachable y z) :
    a x + t x y ≠ a w + t w z ↔ a x + c y = a w + c z :=
  (show ∀ x y i j p q : F2, i + p ≠ j + q → (x + p ≠ y + q ↔ x + i = y + j) by
    decide +kernel) _ _ _ _ _ _ (transmit net ok e f diff path)

theorem agree (net : Network H S t) (ok : Bit (rest H S) c)
    (h : Consistent H S t a) : Agrees H S a c := by
  intro i j k l e f r
  by_cases diff : Different i j k l
  · exact (transport net ok e f diff r).mp (h.2 e f diff r)
  unfold Different at diff
  push Not at diff
  rw [diff.1,diff.2]

theorem necessary (net : Network H S t) (h : Extends H S a c) :
    Consistent H S t a := by
  have inside : Bit (rest H S) c := fun _ _ e => h.1 e.1
  constructor
  · intro i j e s r
    rw [← h.2 i s,← h.2 j r]
    exact h.1 e
  intro i j k l e f d r
  apply (transport net inside e f d r).mpr
  rw [← h.2 i e.1,← h.2 k f.1]
  exact (show ∀ i j k l : F2, i ≠ j → k ≠ l → i + j = k + l by decide +kernel)
    _ _ _ _ (h.1 e.2.2) (h.1 f.2.2)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
