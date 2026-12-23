import MettapediaFourColor.LocalPortTripleRead
import MettapediaFourColor.LocalPortTripleCount

/-!
# The boundary left by removing the three fives

Each surviving boundary edge comes from a corner at one of
the three removed vertices. Conversely these seven corners
account for every sector with two surviving ends.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}

namespace Rows
variable (b : Rows R h J Y)
include b
local notation "r" => sites h J Y
local notation "I" => Triangle.inside (J 2) (J 1) (J 0)

theorem sectors (i : Fin 7) :
    ∃ t, I t ∧ Corner R t (r (i+1)) (r i) := by
  have x : I (J 2) := .inl rfl
  have y : I (J 1) := .inr (.inl rfl)
  have u : I (J 0) := .inr (.inr rfl)
  have a := (b.rims 2 (by decide)).order
  have e := (b.rims 1 (by decide)).order
  have f := (b.rims 0 (by decide)).order
  fin_cases i
  exacts [⟨_,x,a 1⟩,⟨_,x,a 2⟩,⟨_,x,a 3⟩,⟨_,y,e 3⟩,
    ⟨_,u,f 3⟩,⟨_,u,f 4⟩,⟨_,u,f 0⟩]

theorem account (v a t : W) (mem : I v) (off : ¬ I a) (out : ¬ I t)
    (c : Corner R v t a) : ∃ i, r i = a ∧ r (i+1) = t := by
  have ax : ¬a = J 2 := fun e => off (.inl e)
  have ay : ¬a = J 1 := fun e => off (.inr (.inl e))
  have au : ¬a = J 0 := fun e => off (.inr (.inr e))
  have tx : ¬t = J 2 := fun e => out (.inl e)
  have ty : ¬t = J 1 := fun e => out (.inr (.inl e))
  rcases mem with rfl|rfl|rfl
  · obtain ⟨i,l,q⟩ := (b.rims 2 (by decide)).account c
    fin_cases i
    exacts [(ay l.symm).elim,⟨0,l,q⟩,⟨1,l,q⟩,⟨2,l,q⟩,(ty q.symm).elim]
  · obtain ⟨i,l,q⟩ := (b.rims 1 (by decide)).account c
    fin_cases i
    exacts [(au l.symm).elim,(tx q.symm).elim,(ax l.symm).elim,⟨3,l,q⟩,
      (out (.inr (.inr q.symm))).elim]
  obtain ⟨i,l,q⟩ := (b.rims 0 (by decide)).account c
  fin_cases i
  exacts [⟨6,l,q⟩,(ty q.symm).elim,(ay l.symm).elim,⟨4,l,q⟩,⟨5,l,q⟩]

end Rows
end
end FourColor.Augment.Local.Port.Dual.Moment.Triple

namespace FourColor.Augment.Local.Port.Dual.Moment.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance tripleNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

theorem triple_disk {J Y : Fin 7 → Face D} (b : Triple.Rows (rotation D sm) h J Y) :
    PlanarCuts (Triple.off (graph D sm) (J 2) (J 1) (J 0)) (Triple.sites h J Y) := by
  have a := b.seven
  refine planar_disk D sm (I := Triangle.inside (J 2) (J 1) (J 0)) (h := J 1)
    (.inr (.inl rfl)) a.xy.symm ?_ b.distinct (by decide +kernel) b.far b.sectors b.account
  rintro i (rfl|rfl|rfl)
  exacts [.inr a.xy.symm,.inl rfl,.inr a.yu]

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
