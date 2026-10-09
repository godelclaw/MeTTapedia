import Mettapedia.GraphTheory.FourColor.StoppedSixPortCorridor
import Mettapedia.GraphTheory.FourColor.GeneralSlabEmbedding
import Mettapedia.GraphTheory.FourColor.SlabAssembly

/-! # Literal occurrence between the retained stopping caps

The left side is selected by actual source vertices. Its internal edges
remain on that side and its exposed darts are exactly the six input ports.
These finite geometric facts supply an occurrence of every inserted
two-sided corridor, including complete stars and vertex rotation. No
colouring or successful reduction is a recognition hypothesis.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedSixPortCorridor

open CubicRotationByteCertificate StoppedRowCommandConsumers.ChordedC32
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition SerialTangleSmallCutTransfer
open GoertzelV24DeletedRegionRotationSplice ZigzagRing TubeSlab

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- One of the two literal ten-vertex caps in the actual source. -/
def inLeftCap (v : Fin 32) : Prop :=
  v.val = 3 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 15 ∨ v.val = 16 ∨
    v.val = 17 ∨ v.val = 23 ∨ v.val = 24 ∨ v.val = 25 ∨ v.val = 30

instance : DecidablePred inLeftCap := fun v =>
  inferInstanceAs (Decidable (v.val = 3 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 15 ∨ v.val = 16 ∨
    v.val = 17 ∨ v.val = 23 ∨ v.val = 24 ∨ v.val = 25 ∨ v.val = 30))

local instance : DecidablePred (deletedRegionKeep StoppedRowC32RingOccurrence.deleted) :=
  fun v => inferInstanceAs (Decidable (v ∉ StoppedRowC32RingOccurrence.deleted))

theorem cap_edges_checked : ∀ d : RS.D,
    deletedRegionKeep StoppedRowC32RingOccurrence.deleted (RS.vertOf d) →
    deletedRegionKeep StoppedRowC32RingOccurrence.deleted (RS.vertOf (RS.alpha d)) →
    (inLeftCap (RS.vertOf d) ↔ inLeftCap (RS.vertOf (RS.alpha d))) := by
  decide +kernel

theorem cap_ports_checked : ∀ i : Fin 6,
    inLeftCap (RS.vertOf (position 32 (ports.read (2 * i.val)))) ∧
      ¬ inLeftCap (RS.vertOf (position 32 (ports.read (2 * i.val + 1)))) := by
  decide +kernel

attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype

theorem cap_boundary_vertex (b : Fin 6 ⊕ Fin 6) :
    (caps.boundaryVert b).val =
      RS.vertOf (position 32 (ports.read (StoppedRowC32RingOccurrence.portIndex b))) := by
  change RS.vertOf ((StoppedRowC32RingOccurrence.matching b).1.1) = _
  rw [StoppedRowC32RingOccurrence.matching_literal]

theorem cap_internal_shore (i : CapInterior) :
    inLeftCap (caps.interiorVert i).val ↔
      inLeftCap (caps.interiorVert (caps.interiorAlpha i)).val :=
  cap_edges_checked i.1.1 i.1.2 i.2

def leftCapSide {W : Type} : CapVertex ⊕ W → Prop
  | .inl v => inLeftCap v.val
  | .inr _ => False

section Literal
variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
  (T : TwoSidedOpenTangleData W J (Fin 6) (Fin 6))

abbrev literalClosed := caps.composeRotationSystem (asOpen T) (Equiv.refl _)

/-- Incidence and all embedding guards follow from literal cap sewing. -/
def literalOccurrence : SlabOf (literalClosed T) T leftCapSide where
  ι := fun d => composeDartEquiv (.inr d)
  vtx := Sum.inr
  ι_inj := composeDartEquiv.injective.comp Sum.inr_injective
  vtx_inj := Sum.inr_injective
  vtx_not_inner := by intro v h; exact h
  vert_ι := by
    intro d
    change (caps.composeData (asOpen T) (Equiv.refl _)).vertOf
      (composeDartEquiv (.inr d)) = Sum.inr (T.vertOf d)
    rw [composeData_vertOf_composeDartEquiv]
    cases d with
    | inl d => rfl
    | inr b => cases b <;> rfl
  alpha_interior := by intro d; rfl
  in_inner := by
    intro i
    change inLeftCap (caps.boundaryVert (.inl i)).val
    rw [cap_boundary_vertex]
    exact (cap_ports_checked i).1
  out_not_inner := by
    intro i
    change ¬ inLeftCap (caps.boundaryVert (.inr i)).val
    rw [cap_boundary_vertex]
    exact (cap_ports_checked i).2
  out_not_slab := by intro i v; exact Sum.inl_ne_inr
  cubic_slab := by
    intro y ⟨v, hv⟩
    obtain ⟨d, rfl⟩ := composeDartEquiv.surjective y
    change (caps.composeData (asOpen T) (Equiv.refl _)).vertOf
      (composeDartEquiv d) = Sum.inr v at hv
    rw [composeData_vertOf_composeDartEquiv] at hv
    cases d with
    | inl d => exact (Sum.inl_ne_inr hv).elim
    | inr d => exact ⟨d, rfl⟩
  boundary_inner := by
    rintro ⟨⟨y, hi⟩, ho⟩
    obtain ⟨d, rfl⟩ := composeDartEquiv.surjective y
    rcases d with (i | (i | i)) | d
    · change inLeftCap (caps.interiorVert i).val at hi
      change ¬ inLeftCap (caps.interiorVert (caps.interiorAlpha i)).val at ho
      exact (ho ((cap_internal_shore i).mp hi)).elim
    · exact ⟨i, rfl⟩
    · change inLeftCap (caps.boundaryVert (.inr i)).val at hi
      rw [cap_boundary_vertex] at hi
      exact ((cap_ports_checked i).2 hi).elim
    · rcases d with d | (i | i) <;> exact hi.elim

theorem literalOccurrence_rotation : (literalOccurrence T).RotationCompatible := by
  intro d
  change (caps.composeData (asOpen T) (Equiv.refl _)).rho
    (composeDartEquiv (.inr d)) = composeDartEquiv (.inr (T.rho d))
  rw [composeData_rho_apply]
  simp only [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

end Literal

/-- An occurrence is supplied at every height and cyclic attachment phase. -/
def occurrence (phase : Fin 6) (n : Nat) :
    SlabOf (map phase n) (phasedTube 6 phase n) leftCapSide :=
  literalOccurrence (phasedTube 6 phase n)

theorem occurrence_rotation (phase : Fin 6) (n : Nat) :
    (occurrence phase n).RotationCompatible :=
  literalOccurrence_rotation (phasedTube 6 phase n)

end
end Mettapedia.GraphTheory.FourColor.StoppedSixPortCorridor
