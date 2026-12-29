import MettapediaFourColor.LocalPortTrailReflection

/-!
# Filling an actual chart after two phases
-/
namespace FourColor.Augment.Local.Port.Vertex.Trail
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k] {z : Fin k → W}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Wheel Wheel.Parallel Plate Straight.Surround
variable {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {u : P.Label → W}

def Admits (G : SimpleGraph W) (P : Plate) (u : P.Label → W) (p : W → Ink) :=
  ∃ w, P.Possible w ∧ Draw (P.chartGraph G u) p (u ∘ P.rim) w

def Repairs (G : SimpleGraph W) (P : Plate) (u : P.Label → W) (p : W → Ink) :=
  ∃ q r, Cube.Two (P.chartGraph G u) p q ∧ Vertex.Proper G r ∧
    ∀ i, ¬ P.support u i → r i = q i

variable [Finite W] (geo : WheelGeometricDomain.Data R) (h : P.Chart R u)
  (room : P.Boundary) (cut : PlanarCuts (P.chartGraph G u) (u ∘ P.rim))
include geo h room cut

theorem chart (ok : Vertex.Proper (P.chartGraph G u) p) :
    Admits G P u p ↔ Repairs G P u p := by
  constructor
  · rintro ⟨w,fit,design⟩
    obtain ⟨q,t,rfl⟩ := (two cut ok).mp design
    have d : Vertex.Proper (P.chartGraph G u) q := by
      obtain ⟨_,_,_,_,f⟩ := t
      exact f.2.1
    obtain ⟨r,good,keep⟩ := h.restore geo room d fit
    exact ⟨q,r,t,good,keep⟩
  rintro ⟨q,r,t,good,keep⟩
  refine ⟨_,⟨r ∘ u,?_,?_⟩,(two cut ok).mpr ⟨q,t,rfl⟩⟩
  · intro j
    exact keep _ (h.outside geo room j)
  intro c i
  exact good (h.adj ⟨i,rfl⟩)

theorem complete (ok : Vertex.Proper (P.chartGraph G u) p) (paths : Admits G P u p) :
    ∃ r, Vertex.Route (P.chartGraph G u) p r ∧ Vertex.Proper G r := by
  obtain ⟨q,r,⟨_,_,_,f,s⟩,good,keep⟩ := (chart geo h room cut ok).mp paths
  have reached := (f.route ok).trans (s.route f.2.1)
  exact ⟨r,reached.trans (fill_erased (G := G) (I := P.support u) keep),good⟩

end
end FourColor.Augment.Local.Port.Vertex.Trail
