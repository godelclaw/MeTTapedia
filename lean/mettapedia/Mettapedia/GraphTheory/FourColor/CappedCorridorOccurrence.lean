import Mettapedia.GraphTheory.FourColor.CappedCorridorConstruction
import Mettapedia.GraphTheory.FourColor.HexagonalTubePhaseReduction

/-!
# Independent literal occurrence in a capped corridor

The complete corridor sits between the two actual caps. Its incidence,
ordered boundaries, complete stars and vertex rotation are read directly
from the sewing operation. No successful colouring, later occurrence or
facial-size hypothesis is supplied to this recognition theorem.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition SerialTangleSmallCutTransfer
open ZigzagRing TubeSlab

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable (k : ℕ) [NeZero k] (hk : 2 ≤ k)

/-- The geometric side is the left cap, identified by its actual vertices. -/
def leftCapSide {W : Type} : CapVertex k ⊕ W → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => False
  | .inr _ => False

section Literal
variable {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
  (T : TwoSidedOpenTangleData W J (Fin k) (Fin k))

abbrev literalClosed := (caps k hk).composeRotationSystem (asOpen T) (Equiv.refl _)

/-- All embedding guards are consequences of the actual cap sewing. -/
def literalOccurrence : SlabOf (literalClosed k hk T) T (leftCapSide k) where
  ι := fun d => composeDartEquiv (.inr d)
  vtx := Sum.inr
  ι_inj := composeDartEquiv.injective.comp Sum.inr_injective
  vtx_inj := Sum.inr_injective
  vtx_not_inner := by intro v h; exact h
  vert_ι := by
    intro d
    change ((caps k hk).composeData (asOpen T) (Equiv.refl _)).vertOf
      (composeDartEquiv (.inr d)) = Sum.inr (T.vertOf d)
    rw [composeData_vertOf_composeDartEquiv]
    cases d with
    | inl d => rfl
    | inr b => cases b <;> rfl
  alpha_interior := by intro d; rfl
  in_inner := by intro i; trivial
  out_not_inner := by intro i h; exact h
  out_not_slab := by intro i v; exact Sum.inl_ne_inr
  cubic_slab := by
    intro y ⟨v, hv⟩
    obtain ⟨d, rfl⟩ := composeDartEquiv.surjective y
    change ((caps k hk).composeData (asOpen T) (Equiv.refl _)).vertOf
      (composeDartEquiv d) = Sum.inr v at hv
    rw [composeData_vertOf_composeDartEquiv] at hv
    cases d with
    | inl d => exact (Sum.inl_ne_inr hv).elim
    | inr d => exact ⟨d, rfl⟩
  boundary_inner := by
    rintro ⟨⟨y, hi⟩, ho⟩
    obtain ⟨d, rfl⟩ := composeDartEquiv.surjective y
    rcases d with ((d | d) | (i | i)) | d
    · change ¬ True at ho
      exact (ho trivial).elim
    · exact hi.elim
    · exact ⟨i, rfl⟩
    · exact hi.elim
    · rcases d with d | (i | i) <;> exact hi.elim

theorem literalOccurrence_rotation : (literalOccurrence k hk T).RotationCompatible := by
  intro d
  change ((caps k hk).composeData (asOpen T) (Equiv.refl _)).rho
    (composeDartEquiv (.inr d)) = composeDartEquiv (.inr (T.rho d))
  rw [composeData_rho_apply]
  simp only [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

end Literal

attribute [local instance] tubeVertexFintype tubeInteriorFintype

/-- Recognition at every height and cyclic attachment phase. -/
def occurrence (phase : Fin k) (n : ℕ) :
    SlabOf (map k hk phase n) (phasedTube k phase n) (leftCapSide k) :=
  literalOccurrence k hk (phasedTube k phase n)

theorem occurrence_rotation (phase : Fin k) (n : ℕ) :
    (occurrence k hk phase n).RotationCompatible :=
  literalOccurrence_rotation k hk (phasedTube k phase n)

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
