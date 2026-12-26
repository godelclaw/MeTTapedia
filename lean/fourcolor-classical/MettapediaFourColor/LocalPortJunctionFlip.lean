import MettapediaFourColor.LocalPortJunctionDemand

/-!
# Reversing exactly the components that require a change

Each interior component is kept or flipped once. All junction
bits are preserved, even on edges between two junctions.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {S : U → Prop} {x y z w : U}
  {a c : U → F2} {t : U → U → F2}

def Flip (H : SimpleGraph U) (S : U → Prop) (a c : U → F2) (z : U) :=
  ∃ x y, Contact H S x y ∧ (rest H S).Reachable y z ∧ a x = c y

def finish (H : SimpleGraph U) (S : U → Prop) (a c : U → F2) (z : U) :=
  if S z then a z else if Flip H S a c z then c z + 1 else c z

theorem fixed (h : S x) : finish H S a c x = a x := by rw [finish,ite_eq_left h]

theorem uniform (e : (rest H S).Adj y z) : Flip H S a c y ↔ Flip H S a c z := by
  constructor
  · rintro ⟨i,j,h,r,q⟩
    exact ⟨i,j,h,r.trans e.reachable,q⟩
  rintro ⟨i,j,h,r,q⟩
  exact ⟨i,j,h,r.trans e.symm.reachable,q⟩

theorem correct (ok : Agrees H S a c) (e : Contact H S x y) :
    a x ≠ finish H S a c y := by
  rw [finish,ite_eq_right e.2.1]
  split_ifs with h
  · obtain ⟨i,j,r,path,eq⟩ := h
    exact (show ∀ x y i j : F2, i + j = x + y → i = j → x ≠ y + 1 by decide +kernel)
      _ _ _ _ (ok r e path) eq
  exact fun eq => h ⟨x,y,e,.refl _,eq⟩

theorem assemble (net : Network H S t) (inside : Bit (rest H S) c)
    (h : Consistent H S t a) : Extends H S a (finish H S a c) := by
  refine ⟨?_,fun _ e => fixed e⟩
  have ok := agree net inside h
  intro i j e
  by_cases u : S i <;> by_cases v : S j
  · rw [fixed u,fixed v]; exact h.1 e u v
  · rw [fixed u]; exact correct ok ⟨u,v,e⟩
  · rw [fixed v]; exact (correct ok ⟨v,u,e.symm⟩).symm
  have edge : (rest H S).Adj i j := ⟨e,u,v⟩
  rw [finish,finish,ite_eq_right u,ite_eq_right v,uniform edge]
  split_ifs
  · exact fun eq => inside edge (add_right_cancel eq)
  exact inside edge

theorem test (net : Network H S t) : (∃ c, Extends H S a c) ↔ Consistent H S t a := by
  constructor
  · rintro ⟨_,h⟩; exact necessary net h
  intro h
  obtain ⟨_,ok⟩ := interior net
  exact ⟨_,assemble net ok h⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
