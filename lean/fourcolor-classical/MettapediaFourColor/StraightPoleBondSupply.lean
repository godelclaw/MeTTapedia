import MettapediaFourColor.StraightPoleBondArc

/-!
# Odd walks on every offered bond of the same punctured sphere
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable


open Port.Wheel Parallel Ternary

open Port Port.Dual Fin.NatCast
open Port.Wheel.Parallel.Ternary.ThreeFives

open ThreeFives.Diameter

open ThreeFives.Diameter.Barrier
open Moment.Chamber.Layer.Batch
open Crown (ink)

variable {d : G.Dart} {b : Fin 6 → W} {f : W → Ink}
local notation "H" => MultiArc.graph keep R d

open Moment.Chamber.Layer

def OddBonds (J : SimpleGraph W) (p : W → Ink) (z : Fin 6 → W) :=
  ∀ t i j u, Offered t i j → Bond J (z i) (z j) u → Barrier.Arc z u →
    ∃ x, ∃ w : (testGraph J p z u t).Walk x x, w.length % 2 = 1

omit [G.LocallyFinite] in
theorem odd_bonds_iff :
    OddBonds H f b ↔ ¬ ArcPassage H f b := by
  unfold OddBonds ArcPassage Barrier.Clear
  push Not
  simp only

variable [Finite W]

def BondSupply (R : Data G) :=
  ∀ d : G.Dart, TriangleAt R d →
    ∃ b, TriangleRim R d b ∧
      let J := MultiArc.graph keep R d
      (∃ p, Vertex.Proper J p ∧ p ∘ b = w0 ∧ Junction J b p) ∧
      ∀ p, Vertex.Proper J p → p ∘ b = w0 → OddBonds J p b

include geo in
theorem supply_bonds (disk : MultiDisks geo) (openings : LowOpen G)
    (miss : ¬∃ g, Vertex.Proper G g) : BondSupply R := by
  intro d h
  obtain ⟨z,rim,div,restore,alt⟩ := triangle_disk_alternative geo d disk h
  refine ⟨z,rim,?_,?_⟩
  · obtain ⟨p,hp⟩ := triangle_opening d openings h
    have cls := (alt p hp).resolve_left (fun ⟨g,_,c⟩ => miss ⟨g,c⟩)
    obtain ⟨⟨q,hq⟩,s⟩ := from_class div rim.ring hp cls
    obtain ⟨_,⟨_,_,u,_,⟨r,w⟩,j⟩,_⟩ := s q hq
    exact ⟨u,Vertex.route_proper hp r,w,j⟩
  intro p hp home
  apply odd_bonds_iff.mpr
  intro hit
  obtain ⟨_,_,r,_,ok,_⟩ := single_return rim restore hp home hit.erase
  exact miss ⟨r,ok⟩

end
end FourColor.Augment.Local.Straight.Surround
