import MettapediaFourColor.LocalPortPlatePending
import MettapediaFourColor.LocalPortFringeCoalition

/-!
# A calculus of disk repairs and joint vacancy transfer
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Height.Flood
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {P : Plate} {z : P.Label → W} {j : P.Cell} {entry exit : List (Pick P.k)}
  {s t : Finset W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Dual.Moment
open Pentads
open Pentads.Curvature (Euler)
open Pentads.Curvature.Fringe (arena tax Windows)

structure Disk (P : Plate) (R : Data G) (z : P.Label → W) : Prop where
  room : P.Boundary
  joined : P.Joined
  readout : P.Chart R z ∨
    (P.Chart (reflect R) z ∧ P.mirrors ∧ P.back.Boundary ∧ P.back.Joined)

def WindowsFor (R : Data G) :=
  ∀ ⦃P : Plate⦄ ⦃z : P.Label → W⦄, P.Disk R z →
    Divides (P.chartGraph G z) (z ∘ P.rim)

/-- A disk may have several permissible entrances. Which one is used
can depend on the positions still awaiting colour. -/
structure Instruction (P : Plate) (z : P.Label → W) (s t : Finset W) : Prop where
  rest : P.Leaves z t s
  reads : ∃ (j : P.Cell) (entry exit : List (Pick P.k)), P.Reads j entry ∧
    P.Covers exit ∧ (∀ w, Proper w → Pick.Fills entry w → Reaches (Pick.Fills exit) w) ∧
    P.Available z t entry

theorem Instruction.apply [Finite W] (l : P.Instruction z s t)
    (geo : WheelGeometricDomain.Data R) (window : WindowsFor R) (h : P.Disk R z)
    (ok : Vertex.Proper (erase G (· ∈ t)) p) :
    ∃ q, Vertex.Route (P.chartGraph (erase G (· ∈ t)) z) p q ∧
      Vertex.Proper (erase G (· ∈ s)) q := by
  obtain ⟨j,e,b,read,cover,repair,m⟩ := l.reads
  have cut := window h
  rcases h.readout with a|⟨a,_⟩
  · exact a.patch geo h.room cut read cover repair m l.rest ok
  exact a.patch (reflect_geo geo) h.room cut read cover repair m l.rest ok

variable [Fintype W]

/-- Steps are chosen while erasing. Reconstruction runs them in reverse.
The fields on the intermediate graphs need never be chosen independently. -/
inductive Move (R : Data G) [G.LocallyFinite] [Fintype W] (s : Finset W) : Finset W → Prop
  | gather {t : Finset W} : t ⊆ arena R s → Move R s t
  | disk {P : Plate} {z : P.Label → W} {t : Finset W} :
      P.Disk R z → P.Instruction z s t → Move R s t

inductive Program (R : Data G) [G.LocallyFinite] [Fintype W] : Finset W → Prop
  | empty : Program R ∅
  | step {s t : Finset W} : Program R s → s ⊂ t → Move R s t → Program R t

variable (d : Triple.Atlas R) (cuts : SevenCuts R) (stars : StarCuts d.geo)
  (window : WindowsFor R)
include d cuts stars window

theorem Move.lift (m : Move R s t) (ok : Vertex.Proper (erase G (· ∈ t)) p) :
    ∃ q, Vertex.Proper (erase G (· ∈ s)) q := by
  cases m with
  | gather sub =>
    obtain ⟨q,_,h⟩ := Pentads.Curvature.Fringe.coalition d cuts stars (Pentads.reopen sub ok)
    exact ⟨q,h⟩
  | disk h l =>
    obtain ⟨q,_,b⟩ := l.apply d.geo window h ok
    exact ⟨q,b⟩

theorem Program.field (a : Program R s) (ok : Vertex.Proper (erase G (· ∈ s)) p) :
    ∃ q, Vertex.Proper G q := by
  induction a generalizing p with
  | empty => exact ⟨p,fun _ _ e => ok ⟨by simp,by simp,e⟩⟩
  | step _ _ m ih =>
    obtain ⟨q,b⟩ := m.lift d cuts stars window ok
    exact ih b

theorem Program.colour (w : Windows R) (c : G.Preconnected) (balance : Euler G)
    (a : Program R s) (enough : (tax G s).card < 12) : ∃ q, Vertex.Proper G q := by
  obtain ⟨p,b⟩ := Pentads.Curvature.Fringe.holes d.geo w c balance enough
  exact a.field d cuts stars window b

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
