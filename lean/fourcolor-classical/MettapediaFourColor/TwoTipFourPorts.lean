import MettapediaFourColor.MixedRimStars
import MettapediaFourColor.TwoTipFourIndices

/-!
# Actual complete exterior ports of the paired two-tip wheel

The entire exterior retains both tips and every vertex outside the hub
and active rim paths. Ordinary outer values are the last positions of
the actual source stars. An empty path borrows an attached hat from the
nonempty path; the unanchored vertex between adjacent tips is retained.
No injectivity of the outer values or independence of hats is assumed.
-/
namespace FourColor.TwoTipFourPorts

open SimpleGraph Equiv Equiv.Perm PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (k : ℕ) (bound : k ≤ 4)

abbrev Petals := Petal k ⊕ Petal (4 - k)
abbrev slot := TwoTipFourIndices.slot k bound
abbrev tip := TwoTipFourIndices.tip k bound

def keep : Set V := {v | v ≠ d.fst ∧ ∀ p : Petals k, v ≠
  PuncturedStarReturns.rim rotation d (n := 5) (slot k bound p)}

abbrev Exterior := ↥(keep rotation d k bound)
abbrev graph := G.induce (keep rotation d k bound)

variable (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = 10)

local notation "R" => PuncturedStarReturns.rim rotation d (n := 5)

include cyclic arity in
theorem first_kept : R 0 ∈ keep rotation d k bound := by
  refine ⟨(EvenWheelBoundaryReading.petal_adjacent rotation d 0).ne.symm,?_⟩
  intro p same
  have indices := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same
  have value := congrArg Fin.val indices
  have positive : 0 < (slot k bound p).val := TwoTipFourIndices.slot_positive k bound p
  change 0 = (slot k bound p).val at value
  omega

include cyclic arity in
theorem second_kept : R (tip k bound) ∈ keep rotation d k bound := by
  refine ⟨(EvenWheelBoundaryReading.petal_adjacent rotation d (tip k bound)).ne.symm,?_⟩
  intro p same
  have indices := EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same
  exact TwoTipFourIndices.slot_ne_tip k bound p indices.symm

def first : Exterior rotation d k bound :=
  ⟨R 0,first_kept rotation d k bound cyclic arity⟩

def second : Exterior rotation d k bound :=
  ⟨R (tip k bound),second_kept rotation d k bound cyclic arity⟩

variable (tri : Triangular rotation)
  (lower : ∀ i : Fin 10, 5 ≤ G.degree (PuncturedStarReturns.rim rotation d i))
  (chordless : ∀ i j : Fin 10,
    G.Adj (PuncturedStarReturns.rim rotation d i) (PuncturedStarReturns.rim rotation d j) →
      j = i - 1 ∨ j = i + 1)

local notation "B" => MixedRimStars.boundary rotation d cyclic arity tri

include lower chordless in
theorem outer_kept (i : Fin 10) : B i ∈ keep rotation d k bound :=
  ⟨MixedRimStars.boundary_ne_hub rotation d cyclic arity tri lower i,
    fun p => MixedRimStars.boundary_ne_rim rotation d cyclic arity tri lower chordless
      i (slot k bound p)⟩

def outer (i : Fin 10) : Exterior rotation d k bound :=
  ⟨B i,outer_kept rotation d k bound cyclic arity tri lower chordless i⟩

def hatA (i : Fin (k + 1)) : Exterior rotation d k bound :=
  if k = 0 then outer rotation d k bound cyclic arity tri lower chordless 1
  else outer rotation d k bound cyclic arity tri lower chordless ⟨2 * i.val,by
    have := i.isLt
    omega⟩

def freeA (i : Fin k) : Exterior rotation d k bound :=
  outer rotation d k bound cyclic arity tri lower chordless ⟨2 * i.val + 1,by
    have := i.isLt
    omega⟩

def hatB (i : Fin (4 - k + 1)) : Exterior rotation d k bound :=
  if k = 4 then outer rotation d k bound cyclic arity tri lower chordless 0
  else outer rotation d k bound cyclic arity tri lower chordless ⟨2 * k + 1 + 2 * i.val,by
    have := i.isLt
    omega⟩

def freeB (i : Fin (4 - k)) : Exterior rotation d k bound :=
  outer rotation d k bound cyclic arity tri lower chordless ⟨2 * k + 2 + 2 * i.val,by
    have := i.isLt
    omega⟩

theorem hatA_value (positive : 0 < k) (i : Fin (k + 1)) :
    (hatA rotation d k bound cyclic arity tri lower chordless i).val =
      B ⟨2 * i.val,by have := i.isLt; omega⟩ := by
  simp only [hatA,ite_eq_right (by omega : k ≠ 0)]
  rfl

theorem freeA_value (i : Fin k) :
    (freeA rotation d k bound cyclic arity tri lower chordless i).val =
      B ⟨2 * i.val + 1,by have := i.isLt; omega⟩ := rfl

theorem hatB_value (positive : k < 4) (i : Fin (4 - k + 1)) :
    (hatB rotation d k bound cyclic arity tri lower chordless i).val =
      B ⟨2 * k + 1 + 2 * i.val,by have := i.isLt; omega⟩ := by
  simp only [hatB,ite_eq_right (by omega : k ≠ 4)]
  rfl

theorem freeB_value (i : Fin (4 - k)) :
    (freeB rotation d k bound cyclic arity tri lower chordless i).val =
      B ⟨2 * k + 2 + 2 * i.val,by have := i.isLt; omega⟩ := rfl

end
end FourColor.TwoTipFourPorts
