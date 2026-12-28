import MettapediaFourColor.LocalPortRimReverse
import MettapediaFourColor.LocalPortRimTransport

/-!
# Reflection transports the complete colouring and continuation
-/
namespace FourColor.Augment.Local.Port.Dual.RimStep
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k]
  {j : Fin k} {z : Fin k → W} {t : W} {P : Word k → Prop}

open Fin.NatCast
variable (c : Fin k) {Q : Word k → Prop}

def flip (w : Word k) : Word k := fun i => w (c-i)

theorem flip_proper {w : Word k} (h : Proper w) : Proper (flip c w) := by
  intro i
  simpa only [flip,← sub_sub,sub_add_cancel] using (h (c-i-1)).symm

theorem flip_reach {w : Word k} (e : ∀ v, P v → Q (flip c v))
    (ok : Reaches P w) : Reaches Q (flip c w) := by
  intro W finite H z cut p hp read
  obtain ⟨q,path,h⟩ := ok (flip_cut c cut) p hp (by
    funext x
    exact (congrFun read (c-x)).trans (by simp [flip]))
  refine ⟨q,path,?_⟩
  have hq : flip c (q ∘ fun x => z (c-x)) = q ∘ z := by funext i; simp [flip]
  rw [← hq]
  exact e _ h

theorem flip_put (x : Ink) (v : Word k) :
    flip c (put j x v) = put (c-j) x (flip c v) := by
  funext i
  have eq : c-i = j ↔ i = c-j := by constructor <;> intro e <;> first | rw [← e,sub_sub_cancel] | rw [e,sub_sub_cancel]
  simp [flip,put,eq]

theorem flip_lift (e : ∀ v, P v → Q (flip c v))
    (w : Word k) (win : Lift j (Reaches P) w) : Lift (c-j) (Reaches Q) (flip c w) := by
  obtain ⟨x,ne,h,tail⟩ := win
  refine ⟨x,by simpa only [flip,sub_sub_cancel] using ne,?_⟩
  rw [← flip_put]
  exact ⟨flip_proper c h,flip_reach c e tail⟩

theorem flip_rule (e : ∀ v, P v → Q (flip c v))
    (win : ∀ w, Proper w → Reaches (Lift j (Reaches P)) w) :
    ∀ v, Proper v → Reaches (Lift (c-j) (Reaches Q)) v := by
  intro v hv
  have twice : flip c (flip c v) = v := by funext i; simp [flip]
  rw [← twice]
  intro W finite H z cut
  exact flip_reach c (flip_lift c e) (win _ (flip_proper c hv)) cut

end
end FourColor.Augment.Local.Port.Dual.RimStep
