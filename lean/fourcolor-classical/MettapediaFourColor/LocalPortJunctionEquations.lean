import MettapediaFourColor.LocalPortJunctionTrip
import MettapediaFourColor.LocalPortJunctionCriterion

/-!
# Exact elimination to the junctions

Two neighbouring junctions have a unit request. Two contacts
on the same interior component have a request obtained from
their side bits. The requests can all be solved at once exactly
when every closed walk has zero sum.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {U : Type} {H : SimpleGraph U} {S : U → Prop} {x y z w : U}
  {a c : U → F2} {t : U → U → F2}

def request (H : SimpleGraph U) (S : U → Prop) (t : U → U → F2) (x w : U) (d : F2) :=
  (H.Adj x w ∧ S x ∧ S w ∧ d = 1) ∨
    ∃ y z, Contact H S x y ∧ Contact H S w z ∧ Different x y w z ∧
      (rest H S).Reachable y z ∧ d = 1 + t x y + t w z

theorem equations : Consistent H S t a ↔ Solves (request H S t) a := by
  have one : ∀ i j : F2, i ≠ j ↔ i + j = 1 := by decide +kernel
  have chain : ∀ i j k l : F2, i + k ≠ j + l ↔ i + j = 1 + k + l := by decide +kernel
  constructor
  · intro h i j d m
    rcases m with ⟨e,u,v,rfl⟩|⟨y,z,e,f,d,r,rfl⟩
    · exact (one _ _).mp (h.1 e u v)
    exact (chain _ _ _ _).mp (h.2 e f d r)
  intro h
  constructor
  · exact fun _ _ e u v => (one _ _).mpr (h (.inl ⟨e,u,v,rfl⟩))
  exact fun _ _ _ _ e f d p => (chain _ _ _ _).mpr (h (.inr ⟨_,_,e,f,d,p,rfl⟩))

theorem reduction : (∃ a, Consistent H S t a) ↔ Balanced (request H S t) := by
  simp only [equations,solve]

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
