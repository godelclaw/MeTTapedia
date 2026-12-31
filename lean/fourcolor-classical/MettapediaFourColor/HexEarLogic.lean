import MettapediaFourColor.HexEarClasp
import MettapediaFourColor.HexEarMoves
import MettapediaFourColor.HexEarVisit
import MettapediaFourColor.AugmentRup

/-!
# A common reply follows from the connected requests and the returns
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.HexEar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region RimWord RingCut
variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {p : W → Ink} {w : Word 6}

def Expected (f : ℕ → Bool) : Prop :=
  (∀ r ∈ requests, r.2.any f = true) ∧
  ∀ r ∈ questions, (!f r.1 || r.2.2.2.any f) = true

def Refusal (f g : ℕ → Bool) : Prop :=
  ∀ j ∈ joins, (!f j.1 || !g j.2) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
-- Unroll only the Boolean rows. Each suggested inference produces
-- an ordinary proof term checked by the kernel.
theorem consistency (f g : ℕ → Bool) :
    ¬ (Expected f ∧ Expected g ∧ Refusal f g) := by
  intro h
  simp only [Expected,Refusal,requests,questions,joins,List.forall_mem_cons,
    List.any_cons,List.any_nil,Bool.or_false] at h
  refute_rows h

end
end FourColor.Augment.Local.Port.Dual.Moment.HexEar
