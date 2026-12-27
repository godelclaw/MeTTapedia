import MettapediaFourColor.LocalPortSpreadCorner

/-!
# Recover the marks from pentagon pairs and opposite positions on hexagons
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Sheets
open Fence FourColor.Augment.Local.Port.Dual
open Dual.Moment.Chamber.LowFaces Dual.Moment.Chamber.SideBit
open SimpleGraphDartRotation GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {p : V → F2} {d e : G.Dart} {i : F2} {x y z : Face D}
  {A : Face D → Prop}

def seed (D : Data G) (x : Face D) :=
  ∃ d : G.Dart, Dual.Moment.Chamber.LowFaces.small D (left D d) ∧
    Dual.Moment.Chamber.LowFaces.small D (outer D d) ∧
    outer D (advance D d) = x

def hex (D : Data G) (x : Face D) := ShortFaces.size D.toRotationSystem x = 6

def across (D : Data G) (d : G.Dart) :=
  outer D (advance D (advance D (advance D d)))

def step (D : Data G) (y z : Face D) :=
  ∃ d : G.Dart, hex D (left D d) ∧ outer D d = y ∧ across D d = z

def found (D : Data G) (x : Face D) :=
  ∃ y, seed D y ∧ Relation.ReflTransGen (step D) y x

/-- At each marked neighbour, a hexagon has just the opposite one
as its second mark. Other faces see only tips of adjacent pentagons. -/
structure Aligned (D : Data G) (A : Face D → Prop) : Prop extends Pattern D A where
  start : ∃ x, seed D x
  tips : ∀ x, seed D x → A x
  straight : ∀ d : G.Dart, hex D (left D d) → A (outer D d) →
    A (across D d) ∧ ∀ x, (dualGraph D).Adj (left D d) x → A x →
      x = outer D d ∨ x = across D d
  rest : ∀ x y, ¬hex D x → (dualGraph D).Adj x y → A y → seed D y

theorem included (h : Aligned D A) (b : found D x) : A x := by
  obtain ⟨y,a,t⟩ := b
  induction t with
  | refl => exact h.tips y a
  | tail _ e ih =>
    obtain ⟨d,k,rfl,rfl⟩ := e
    exact (h.straight d k ih).1

theorem sideways (h : Aligned D A) (a : near D x y) (b : near D x z)
    (u : found D y) (v : A z) : found D z := by
  have iy := included h u
  rcases a with rfl|a
  · rcases b with rfl|⟨_,d,_,rfl,rfl⟩
    · exact u
    exact (h.separate d iy v).elim
  rcases b with rfl|b
  · obtain ⟨_,d,_,rfl,rfl⟩ := a
    exact (h.separate d v iy).elim
  by_cases k : hex D x
  · obtain ⟨_,d,_,rfl,rfl⟩ := a
    rcases (h.straight d k iy).2 z b v with rfl|rfl
    · exact u
    obtain ⟨r,j,l⟩ := u
    exact ⟨r,j,l.tail ⟨d,k,rfl,rfl⟩⟩
  exact ⟨_,h.rest x z k b v,.refl⟩

end Sheets

end
end FourColor.Augment.Local.Port.Height
