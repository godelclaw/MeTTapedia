import MettapediaFourColor.LocalPortDiamondGuard

/-!
# A terminal patch can be reached from each starting pentagon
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

theorem Across.coupled (w : Across G S x y) : Coupled G y := by
  obtain ⟨_,_,_,_,a,b⟩ := w
  exact ⟨a.degrees.2.1,b.contact⟩

abbrev Reach (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) :=
  Relation.ReflTransGen (Across G S)

theorem stays (walk : Reach G S x y) (a : Coupled G x) : Coupled G y := by
  cases walk with
  | refl => exact a
  | tail _ w => exact w.coupled

def Sink (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop) (x : W) :=
  ∀ y, ¬ Across G S x y

theorem reached [Finite W] (atlas : Atlas R) (xu : G.Adj x u) (op : Defect G x u p) :
    (∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q) ∨
    ∃ z v q, Reach G S x z ∧ Sink G S z ∧ G.Adj z v ∧
      Vertex.Route (erase G S) p q ∧ Defect G z v q := by
  rcases finish_or_terminal (A := Reach G S x) atlas .refl xu op with ok|⟨z,v,q,t,e,m,d⟩
  · exact .inl ok
  exact .inr ⟨z,v,q,t.1,fun j g => t.2 j g (.tail t.1 g),e,m,d⟩

/-- Keep all edges between large vertices throughout. -/
def Low (G : SimpleGraph W) [G.LocallyFinite] (v : W) := G.degree v ≤ 6

/-- At each exit from the terminal patch the far tip is isolated
among fives, or two large neighbours flank its only five. -/
def Sheltered (R : Data G) (z : W) :=
  ∀ ⦃c y h t⦄, Along G (Low G) z c → Seam G (Low G) c y h t →
    Coupled G y → Guard R y h t

theorem at_sink [Finite W] (geo : WheelGeometricDomain.Data R)
    (clear : ∀ ⦃c y h t⦄, Seam G (Low G) c y h t → NoFifth G y t)
    (z : W) (sink : Sink G (Low G) z) : Sheltered R z := by
  intro c y h t path seam pair
  apply seam.guard geo pair (fun _ _ a => a) _ (clear seam.flip) (clear seam)
  exact fun e => sink y ⟨c,h,t,path,seam,e⟩

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
