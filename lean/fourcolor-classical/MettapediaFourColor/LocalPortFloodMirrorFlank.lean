import MettapediaFourColor.LocalPortFloodFlankPlay566666

/-!
# Reading a flank in the other direction
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
open Crown (ink)
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10



variable {k : ℕ} [NeZero k] {L M : Layout 1 k} {A : Set (Fin k)} {r : Index 1}

theorem Mirror.accepts (sym : Mirror M L) (play : Accepts L A) :
    Accepts M (flipSet A) := by
  intro w ok a tie
  have prop : Proper (fun i => w (1 - i)) := by
    intro i
    change w (1 - i) ≠ w (1 - (i+1))
    rw [show 1 - (i+1) = -i by abel,show 1 - i = -i+1 by abel]
    exact Ne.symm (ok _)
  have anchor (i : Fin k) (p : i ∈ A) : w (1 - i) = a := tie _ (flip_member.mpr p)
  intro V _ G z cuts p use agree
  obtain ⟨q,m,t⟩ := play _ prop _ anchor (flip_disk cuts) p use
    (congrArg (fun l : Word k => fun i => l (1 - i)) agree)
  exact ⟨q,m,sym.ready (w := q ∘ z) t⟩

theorem FlankTest.mirror (o : FlankTest L A r) (s : Mirror L M) (b : Mirror M L) :
    FlankTest M (flipSet A) (-r) := by
  obtain ⟨_,f⟩ := o.order
  refine ⟨?_,s.early o.early,⟨_,flip_order f⟩,?_,?_⟩
  · intro j p q
    apply o.gap (1 - (j+1)) q
    rwa [show 1 - (j+1)+1 = 1 - j by abel]
  · intro a m
    obtain ⟨i,j,n,u,v,x,y⟩ := o.sides (1 - a) m
    exact ⟨1 - i,1 - j,fun e => n (sub_right_inj.mp e),u.back,v.back,
      mt flip_member.mp x,mt flip_member.mp y⟩
  intro j hit only
  have inside : L.Joined r (1 - j) := by simpa only [neg_neg] using b _ _ hit
  have unique (i) (t : L.Joined i (1 - j)) : i = r :=
    neg_injective (only _ (by simpa only [sub_sub_cancel] using s _ _ t))
  obtain ⟨here,others⟩ := o.mark _ inside unique
  refine ⟨here,fun i h => ?_⟩
  rcases others (1 - i) h with e|e
  · exact .inl (sub_right_inj.mp e)
  exact .inr (by simpa only [sub_sub_cancel] using s.twin e)

end Flood

end
end FourColor.Augment.Local.Port.Height
