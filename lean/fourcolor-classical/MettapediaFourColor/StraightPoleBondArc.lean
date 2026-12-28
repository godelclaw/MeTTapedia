import MettapediaFourColor.StraightPoleTriangleBond

/-!
# An exact connected cut test for two rounds and full reconstruction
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

def ArcPassage (J : SimpleGraph W) (p : W → Ink) (b : Fin 6 → W) :=
  ∃ t i j u, Offered t i j ∧ Bond J (b i) (b j) u ∧ Barrier.Arc b u ∧
    Barrier.Clear (testGraph J p b u t)

theorem ArcPassage.erase {J : SimpleGraph W} (h : ArcPassage J f b) : Passage J f b := by
  obtain ⟨t,i,j,u,a,h,_,l⟩ := h
  exact ⟨t,i,j,u,a,h,l⟩

variable [Finite W]
include geo

theorem two_arc (h : TriangleAt R d) (rim : TriangleRim R d b)
    (div : Divides H b) (ok : Vertex.Proper H f) (home : f ∘ b = w0)
    {e : Ink} (nz : e ≠ 0) (diff : ink 3 ≠ e)
    (s : Batch.Two G H f (ink 3) e) : ArcPassage H f b := by
  have sub : H ≤ G := fun _ _ g => g.2.2
  have pair : Batch.Two G H f (ink 3) (ink 1) :=
    (Batch.two_iff sub ok (by decide +kernel) (by decide +kernel) (by decide +kernel)).mpr
      ((Batch.two_iff sub ok (by decide +kernel) nz diff).mp s)
  obtain ⟨q,r,g,t,c⟩ := pair
  have test : Barrier.Twice H f b := ⟨q,r,g,t,TriangleRim.direct_of_full geo h rim c⟩
  obtain ⟨y,i,j,u,row,bd,clear⟩ := (bond_iff rim.ring home ok rim.distinct).mp test
  exact ⟨y,i,j,u,row,bd,bd.arc div rim.ring,clear⟩

theorem triangle_bond (disk : MultiDisks geo) (t : TriangleAt R d) :
    ∃ b, TriangleRim R d b ∧
      ∀ p, Vertex.Proper H p → p ∘ b = w0 →
        (ArcPassage H p b → OneReturn R d b p) ∧
        ∀ e : Ink, e ≠ 0 → ink 3 ≠ e →
          (Batch.Two G H p (ink 3) e ↔ ArcPassage H p b) := by
  obtain ⟨w,rim,div,restore,_⟩ := triangle_disk_alternative geo d disk t
  refine ⟨w,rim,fun p ok home => ?_⟩
  have act (a : ArcPassage H p w) := single_return rim restore ok home a.erase
  exact ⟨act,fun _ n e => ⟨two_arc geo t rim div ok home n e,fun a => one_two (act a) n e⟩⟩

end
end FourColor.Augment.Local.Straight.Surround
