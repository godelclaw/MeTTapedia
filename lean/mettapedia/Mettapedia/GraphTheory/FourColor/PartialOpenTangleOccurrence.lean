import Mettapedia.GraphTheory.FourColor.OpenTangleDartRecognition
import Mettapedia.GraphTheory.FourColor.PartialOpenFaceReturn

/-! # Exact partial occurrences retain their unrecorded edge pairing

All darts at the selected vertices are recorded, including candidate ports
that meet one another. Known internal reversals and all vertex rotations
are preserved. Ambient reversal decides which candidate ports leave and
which form actual wires; no exterior attachment is discarded.
-/

namespace Mettapedia.GraphTheory.FourColor.PartialOpenTangleOccurrence

open Equiv
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence OpenTanglePortReplacement

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E W I B : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A complete vertex-star reading, without an exposure requirement on
the candidate boundary darts. -/
structure Frame (P : OpenTangleData W I B) (RS : RotationSystem V E) (keep : V → Prop) where
  vertex : W ≃ {v // keep v}
  darts : I ⊕ B ≃ RetainedDart RS keep
  alpha : ∀ i, (darts (.inl (P.interiorAlpha i))).val=RS.alpha (darts (.inl i)).val
  vert : ∀ d, (vertex (P.vertOf d)).val=RS.vertOf (darts d).val
  rotation : ∀ d, (darts (P.rho d)).val=RS.rho (darts d).val

namespace Frame
variable {P : OpenTangleData W I B} {RS : RotationSystem V E} {keep : V → Prop}
  (F : Frame P RS keep)

def raw (d : I ⊕ B) : RS.D := (F.darts d).val

theorem raw_injective : Function.Injective F.raw :=
  Subtype.val_injective.comp F.darts.injective

theorem raw_alpha (i : I) : F.raw (.inl (P.interiorAlpha i))=RS.alpha (F.raw (.inl i)) :=
  F.alpha i

def internalReturn (p : B) : Prop := keep (RS.vertOf (RS.alpha (F.raw (.inr p))))

theorem internal_kept (i : I) : keep (RS.vertOf (RS.alpha (F.raw (.inl i)))) := by
  rw [← F.raw_alpha]
  exact (F.darts (.inl (P.interiorAlpha i))).property

theorem wire_exists (p : B) (h : F.internalReturn p) :
    ∃ q : B, F.raw (.inr q)=RS.alpha (F.raw (.inr p)) := by
  obtain ⟨i|q,hq⟩ := F.darts.surjective ⟨RS.alpha (F.raw (.inr p)),h⟩
  · have equal : F.raw (.inl i)=RS.alpha (F.raw (.inr p)) := congrArg Subtype.val hq
    have opposite : F.raw (.inl (P.interiorAlpha i))=F.raw (.inr p) := by
      rw [F.raw_alpha,equal,RS.alpha_involutive]
    cases F.raw_injective opposite
  · exact ⟨q,congrArg Subtype.val hq⟩

def wireMate (p : B) : B :=
  if h : F.internalReturn p then Classical.choose (F.wire_exists p h) else p

theorem wireMate_eq (p : B) (h : F.internalReturn p) :
    F.raw (.inr (F.wireMate p))=RS.alpha (F.raw (.inr p)) := by
  dsimp only [wireMate]
  rw [dif_pos h]
  exact Classical.choose_spec (F.wire_exists p h)

theorem wireMate_outside (p : B) (h : ¬F.internalReturn p) : F.wireMate p=p :=
  dif_neg h

theorem wireMate_internal (p : B) (h : F.internalReturn p) : F.internalReturn (F.wireMate p) := by
  unfold internalReturn
  rw [F.wireMate_eq p h,RS.alpha_involutive]
  exact (F.darts (.inr p)).property

theorem wireMate_ne (p : B) (h : F.internalReturn p) : F.wireMate p≠p := by
  intro eq
  have same := F.wireMate_eq p h
  rw [eq] at same
  exact RS.alpha_fixfree _ same.symm

theorem wireMate_involutive : Function.Involutive F.wireMate := by
  intro p
  by_cases h : F.internalReturn p
  · apply Sum.inr_injective
    apply F.raw_injective
    rw [F.wireMate_eq _ (F.wireMate_internal p h),F.wireMate_eq p h,RS.alpha_involutive]
  · rw [F.wireMate_outside p h,F.wireMate_outside p h]

theorem wireMate_nonfix_iff (p : B) : F.wireMate p≠p ↔ F.internalReturn p := by
  constructor
  · intro ne
    by_contra outside
    exact ne (F.wireMate_outside p outside)
  · exact F.wireMate_ne p

/-- Precisely the candidate ports that cross the actual vertex shore. -/
def exposed : {p : B // ¬F.internalReturn p} ≃ BoundaryDart RS keep :=
  Equiv.ofBijective (fun p => ⟨F.darts (.inr p.val),p.property⟩) ⟨by
    intro p q eq
    apply Subtype.ext
    exact Sum.inr.inj (F.darts.injective (congrArg Subtype.val eq)),by
    intro b
    obtain ⟨i|p,eq⟩ := F.darts.surjective b.val
    · exact (b.property (by rw [← eq]; exact F.internal_kept i)).elim
    · have outside : ¬F.internalReturn p := by
        change ¬keep (RS.vertOf (RS.alpha (F.darts (.inr p)).val))
        rw [eq]
        exact b.property
      exact ⟨⟨p,outside⟩,Subtype.ext eq⟩⟩

variable [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]

/-- Exact facial return still holds before exposing the internal wires. -/
theorem opposite_face_next (p : B) :
    dartOrbitFace RS (RS.alpha (F.raw (.inr p)))=
      dartOrbitFace RS (F.raw (.inr (returnCode P p))) :=
  PartialOpenFaceReturn.opposite_face_next RS P F.raw F.rotation F.alpha p

end Frame

variable {P : OpenTangleData W I B} {RS : RotationSystem V E} {keep : V → Prop}
  (root : RetainedDart RS keep)
  (occ : OpenTangleIsomorphism.Iso P (ofVertexSide RS keep root))

/-- An ordinary exposed occurrence supplies the same partial reading.
The more general reading also permits extra returning port pairs. -/
def ofIso : Frame P RS keep where
  vertex := occ.vertex
  darts := occ.darts.trans (retainedDartEquivInternalSumBoundary RS keep).symm
  alpha i := congrArg (fun d => d.val.val) (occ.alpha i)
  vert d := by
    have h := congrArg Subtype.val (occ.vert d)
    cases d <;> exact h
  rotation d := by
    change ((retainedDartEquivInternalSumBoundary RS keep).symm
      (Equiv.sumCongr occ.interior occ.boundary (P.rho d))).val=_
    rw [occ.rotation,ofVertexSide_rho_underlying]
    rfl

theorem ofIso_exposed (p : B) : ¬(ofIso root occ).internalReturn p :=
  (occ.boundary p).property

def allExposed : B ≃ {p : B // ¬(ofIso root occ).internalReturn p} where
  toFun p := ⟨p,ofIso_exposed root occ p⟩
  invFun p := p.val
  left_inv _ := rfl
  right_inv _ := rfl

end
end Mettapedia.GraphTheory.FourColor.PartialOpenTangleOccurrence
