import Mettapedia.GraphTheory.FourColor.OpenTanglePortReplacement
import Mettapedia.GraphTheory.FourColor.GoertzelV24FaceDualConnectedness

/-! # Facial return of a partially recorded embedded patch

Only recorded internal reversals and all vertex rotations are needed.
Unpaired ports may leave the patch or meet another unpaired port by an
actual unrecorded wire. Their opposite-face observations still follow the
same exact first-return code.
-/

namespace Mettapedia.GraphTheory.FourColor.PartialOpenFaceReturn

open Equiv Equiv.Perm
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open OpenTangleMarkedFace OpenTanglePortReplacement SerialTangleFaceTransfer SerialTangleFaceCode
open GoertzelV24RetainedRegionBoundaryOrder GoertzelV24OrderedCutFaceReturnProfile
open GoertzelV24BoundaryFaceReturnProfile
open GoertzelV24SeamFaceArc

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E W I B : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  (RS : RotationSystem V E) (P : OpenTangleData W I B) (read : I ⊕ B → RS.D)
  (rotation : ∀ d, read (P.rho d)=RS.rho (read d))
  (reversal : ∀ i, read (.inl (P.interiorAlpha i))=RS.alpha (read (.inl i)))

include rotation reversal in
theorem interior_step (i : I) :
    dartOrbitFace RS (read (openPhi P (.inl i)))=dartOrbitFace RS (read (.inl i)) := by
  change dartOrbitFace RS (read (P.rho (.inl (P.interiorAlpha i))))=_
  rw [rotation,reversal]
  exact dartOrbitFace_phi_eq RS _

include rotation in
theorem boundary_step (b : B) :
    dartOrbitFace RS (read (openPhi P (.inr b)))=
      dartOrbitFace RS (RS.alpha (read (.inr b))) := by
  change dartOrbitFace RS (read (P.rho (.inr b)))=_
  rw [rotation]
  exact (dartOrbitFace_alpha_eq_dartOrbitFace_rho RS _).symm

include rotation reversal in
/-- The opposite face at the first port is the face at its next port.
No exposure condition or independently chosen cyclic order is used. -/
theorem opposite_face_next (b : B) :
    dartOrbitFace RS (RS.alpha (read (.inr b)))=
      dartOrbitFace RS (read (.inr (returnCode P b))) := by
  let t := firstPositiveHitTime (openPhi P) Boundary (.inr b) trivial
  have positive : 0 < t := firstPositiveHitTime_pos (openPhi P) Boundary (.inr b) trivial
  have along : ∀ i : Nat, 0 < i → i ≤ t →
      dartOrbitFace RS (read (((openPhi P)^i) (.inr b)))=
        dartOrbitFace RS (RS.alpha (read (.inr b))) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro pos le
      by_cases zero : i=0
      · subst i
        simpa only [zero_add,pow_one] using boundary_step RS P read rotation b
      · have hi : 0 < i := by omega
        have before := not_hit_before_firstPositiveHitTime (openPhi P) Boundary (.inr b) trivial hi
          (show i < t by omega)
        cases eq : ((openPhi P)^i) (.inr b) with
        | inl j =>
          rw [pow_succ',Equiv.Perm.mul_apply,eq,interior_step RS P read rotation reversal]
          rw [← eq]
          exact ih hi (by omega)
        | inr p => exact (before (eq.symm ▸ trivial)).elim
  have endpoint : (.inr (returnCode P b) : I ⊕ B)=((openPhi P)^t) (.inr b) := by
    let last := nextHitPerm (openPhi P) Boundary ⟨.inr b,trivial⟩
    change (.inr ((boundaryCoordinate I B) last) : I ⊕ B)=last.val
    rcases last with ⟨i|p,h⟩
    · exact h.elim
    · rfl
  rw [endpoint]
  exact (along t positive le_rfl).symm

end
end Mettapedia.GraphTheory.FourColor.PartialOpenFaceReturn
