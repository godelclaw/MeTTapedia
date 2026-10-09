import Mettapedia.GraphTheory.FourColor.GeneralSlabEmbedding
import Mettapedia.GraphTheory.FourColor.SlabAssembly
import Mettapedia.GraphTheory.FourColor.ZigzagTubePhaseReduction

/-! # Geometric occurrence in a literal two-cap sewing

A shore of the cap tangle contains exactly the input ports and no output
ports. Its internal edges remain on that shore. These geometric facts supply
the complete occurrence and rotation of every sewn two-sided piece. Neither
colourability nor successful reduction is a recognition hypothesis.
-/

namespace Mettapedia.GraphTheory.FourColor.LiteralCapSlab

open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition SerialTangleSmallCutTransfer TubeSlab

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {k : Nat} [NeZero k] {V I : Type}

structure Shore (caps : OpenTangleData V I (Fin k ⊕ Fin k)) where
  inside : V → Prop
  edge : ∀ i, inside (caps.interiorVert i) ↔ inside (caps.interiorVert (caps.interiorAlpha i))
  left : ∀ i, inside (caps.boundaryVert (.inl i))
  right : ∀ i, ¬ inside (caps.boundaryVert (.inr i))

variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (caps : OpenTangleData V I (Fin k ⊕ Fin k)) (shore : Shore caps)
  {W J : Type} [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
  (T : TwoSidedOpenTangleData W J (Fin k) (Fin k))

def inner : V ⊕ W → Prop
  | .inl v => shore.inside v
  | .inr _ => False

abbrev closed := caps.composeRotationSystem (asOpen T) (Equiv.refl _)

/-- All embedding guards follow from the cap shore and the literal sewing. -/
def occurrence : SlabOf (closed caps T) T (inner caps shore) where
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
  in_inner := shore.left
  out_not_inner := shore.right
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
    · change shore.inside (caps.interiorVert i) at hi
      change ¬ shore.inside (caps.interiorVert (caps.interiorAlpha i)) at ho
      exact (ho ((shore.edge i).mp hi)).elim
    · exact ⟨i, rfl⟩
    · exact (shore.right i hi).elim
    · rcases d with d | (i | i) <;> exact hi.elim

theorem occurrence_rotation : (occurrence caps shore T).RotationCompatible := by
  intro d
  change (caps.composeData (asOpen T) (Equiv.refl _)).rho
    (composeDartEquiv (.inr d)) = composeDartEquiv (.inr (T.rho d))
  rw [composeData_rho_apply]
  simp only [Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

end
end Mettapedia.GraphTheory.FourColor.LiteralCapSlab
