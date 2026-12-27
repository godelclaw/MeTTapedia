import MettapediaFourColor.LocalPortDiamondTerminal

/-!
# Two close tips and a pentagon path back to a seam
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}
variable {u : W}

theorem Seam.pair (w : Seam G S x y h t) (ex : Exposed G S x) (ey : Exposed G S y) :
    ∀ z, z = x ∨ z = y → ∃ v, Across G S z v ∧ (v = x ∨ v = y) := by
  rintro _ (rfl|rfl)
  · exact ⟨y,⟨_,_,_,.start ⟨w.free.1,w.degrees.1⟩,w,ey⟩,.inr rfl⟩
  exact ⟨x,⟨_,_,_,.start ⟨w.free.2.1,w.degrees.2.1⟩,w.reverse,ex⟩,.inl rfl⟩

variable [Finite W] (atlas : Atlas R)
include atlas

theorem Seam.repair (w : Seam G S x y h t) (ex : Exposed G S x) (ey : Exposed G S y)
    (a : G.Adj x u) (op : Defect G x u p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q :=
  finish (A := fun z => z = x ∨ z = y) atlas (w.pair ex ey) (.inl rfl) a op

theorem Seam.path (w : Seam G S x y h t) (ey : Exposed G S y) (back : Along G S y x)
    (a : G.Adj y u) (op : Defect G y u p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  apply finish (A := fun z => z = y) atlas _ rfl a op
  intro z ez
  subst z
  exact ⟨y,⟨x,h,t,back,w,ey⟩,rfl⟩

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
