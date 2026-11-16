import MettapediaFourColor.FivePortPentagonSupport
import MettapediaFourColor.FivePortArbitraryOrder

/-!
# A literal pentagonal cap supplies complete original-side witnesses

An exact incidence equivalence transports the established cap construction
to original retained darts. The five terminal types are supplied without an
input colouring, and their cardinality is independent of physical port order.
-/
namespace FourColor.FiveCycleCapRealization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition TubeSlab
open FivePortJointSupport (Kind rawWord primaryKinds)

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (keep : V → Prop)

local notation "RS" => data.toRotationSystem
local notation "cap" => CycleCap.cap 5 (by decide)

structure Realization where
  vertex : Fin 5 → V
  vertex_injective : Function.Injective vertex
  darts : CycleCap.AllDart 5 ≃ RetainedDart data.toRotationSystem keep
  based : ∀ d, (darts d).val.fst = vertex ((CycleCap.cap 5 (by decide)).vertOf d)
  flip : ∀ d : CycleCap.Dart 5,
    ((darts (.inl d)).val).symm = (darts (.inl (CycleCap.flip 5 d))).val
  exits : ∀ i : Fin 5, ¬ keep ((darts (.inr (.inr i))).val).snd

namespace Realization
variable {data keep} (C : Realization data keep)

def field (colouring : (cap).Coloring) (proper : (cap).IsTaitColoring colouring) :
    SideColoring RS keep where
  color d := colouring (C.darts.symm d)
  alpha_internal d inside := by
    obtain ⟨raw,rfl⟩ := C.darts.surjective d
    cases raw with
    | inl edge =>
      have opposite : (⟨(C.darts (.inl edge)).val.symm,inside⟩ : RetainedDart RS keep) =
          C.darts (.inl (CycleCap.flip 5 edge)) := Subtype.ext (C.flip edge)
      change colouring (C.darts.symm ⟨(C.darts (.inl edge)).val.symm,inside⟩) = _
      rw [opposite]
      simpa only [Equiv.symm_apply_apply,CycleCap.cap,CycleCap.interiorAlpha,
        Equiv.coe_fn_mk] using proper.1 edge
    | inr port =>
      cases port with
      | inl empty => exact nomatch empty
      | inr i => exact (C.exits i inside).elim
  ne_zero d := proper.2.2 (C.darts.symm d)
  proper d e same different := by
    apply proper.2.1
    · apply C.vertex_injective
      have first := C.based (C.darts.symm d)
      have second := C.based (C.darts.symm e)
      simp only [Equiv.apply_symm_apply] at first second
      exact first.symm.trans (same.trans second)
    · exact C.darts.symm.injective.ne different

def outPort (i : Fin 5) : BoundaryDart RS keep :=
  ⟨C.darts (.inr (.inr i)),C.exits i⟩

theorem ports_bijective : Function.Bijective C.outPort := by
  constructor
  · intro i j same
    have actual := C.darts.injective (congrArg (fun p : BoundaryDart RS keep => p.val) same)
    exact Sum.inr.inj (Sum.inr.inj actual)
  · intro p
    obtain ⟨raw,same⟩ := C.darts.surjective p.val
    cases raw with
    | inl edge =>
      exfalso
      apply p.property
      have opposite := C.flip edge
      rw [same] at opposite
      change keep p.val.val.symm.fst
      rw [opposite]
      exact (C.darts (.inl (CycleCap.flip 5 edge))).property
    | inr port =>
      cases port with
      | inl empty => exact nomatch empty
      | inr i => exact ⟨i,Subtype.ext same⟩

def order : Fin 5 ≃ BoundaryDart RS keep := Equiv.ofBijective C.outPort C.ports_bijective

theorem primary : primaryKinds ⊆ FivePortSideSupport.kinds RS keep C.order := by
  intro kind member
  obtain ⟨a,valid,word⟩ := FivePortPentagonSupport.primary_exists kind member
  apply (FivePortSideSupport.mem_kinds RS keep C.order kind).mpr
  refine ⟨C.field (CycleCap.coloringOf 5 a) (CycleCap.coloringOf_isTait 5 (by decide) valid),?_⟩
  intro i
  change CycleCap.coloringOf 5 a (C.darts.symm (C.darts (.inr (.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  exact word i

include C in
theorem cardinality (order : Fin 5 ≃ BoundaryDart RS keep) :
    5 ≤ (FivePortSideSupport.kinds RS keep order).card := by
  have bound := Finset.card_le_card (primary C)
  rw [FivePortJointSupport.primary_card] at bound
  exact bound.trans (FivePortArbitraryOrder.cardinality RS keep C.order order)

end Realization
end
end FourColor.FiveCycleCapRealization
