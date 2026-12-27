import MettapediaFourColor.LocalPortFloodAlternatives

/-!
# Reflecting flank data and the anchor order together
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
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] {L : Layout n k} {A B : Set (Fin k)}

def flipSet (A : Set (Fin k)) : Set (Fin k) := {i | 1 - i ∈ A}

theorem flip_member {i : Fin k} : 1 - i ∈ flipSet A ↔ i ∈ A := by
  change 1 - (1 - i) ∈ A ↔ _
  rw [sub_sub_cancel]

theorem Near.mirror {i j : Fin k} (h : Near i j) : Near (1 - i) (1 - j) := by
  rcases h with rfl|rfl
  · right
    abel
  left
  abel

theorem Near.back {i j : Fin k} (h : Near (1 - i) j) : Near i (1 - j) := by
  simpa only [sub_sub_cancel] using h.mirror

variable {M : Layout n k}

theorem Mirror.twin (s : Mirror L M) {i : Fin k} (t : Twin L i) : Twin M (1 - i) := by
  obtain ⟨a,b,n,u,w⟩ := t
  exact ⟨-a,-b,fun e => n (neg_injective e),s _ _ u,s _ _ w⟩

theorem Mirror.early (s : Mirror L M) (f : First L (· ∈ A)) : First M (· ∈ flipSet A) := by
  intro i x
  rcases f (1 - i) x with t|⟨j,l,n,r⟩|⟨a,b,m,p,q,u,v⟩
  · exact .inl (by simpa only [sub_sub_cancel] using s.twin t)
  · exact .inr (.inl ⟨1 - j,l.back,mt flip_member.mp n,s.twin r⟩)
  exact .inr (.inr ⟨1 - a,1 - b,fun e => m (sub_right_inj.mp e),
    flip_member.mpr p,flip_member.mpr q,u.back,v.back⟩)

theorem flip_order {h : Fin k → ℕ} (f : Order (· ∈ A) h) :
    Order (· ∈ flipSet A) (fun i => h (1 - i)) := by
  intro a m i j u v
  have turn {t} (e : Forward (· ∈ flipSet A) (fun i => h (1 - i)) a t) :
      Forward (· ∈ A) h (1 - a) (1 - t) := by
    obtain ⟨l,b,q,r,x,z⟩ := e
    exact ⟨l.mirror,1 - b,q,fun t => r (sub_right_inj.mp t),x,z.mirror⟩
  exact sub_right_inj.mp (f _ m _ _ (turn u) (turn v))

theorem Flip.twin (s : Flip L) {i : Fin k} (t : Twin L i) : Twin L (1 - i) :=
  Mirror.twin s t

theorem Flip.early (s : Flip L) (f : First L (· ∈ A)) : First L (· ∈ flipSet A) :=
  Mirror.early s f

theorem OptionAt.mirror (o : OptionAt L A) (s : Mirror L M) (b : Mirror M L) :
    OptionAt M (flipSet A) := by
  obtain ⟨_,f⟩ := o.test.order
  refine ⟨⟨?_,?_,s.early o.test.early,_,flip_order f⟩,?_,?_,b.strategy
    (fun _ => flip_member) o.strategy⟩
  · intro j p q
    apply o.test.gap (1 - (j+1)) q
    rwa [show 1 - (j+1)+1 = 1 - j by abel]
  · intro i p
    obtain ⟨j,u,v⟩ := o.test.touch (1 - i) p
    exact ⟨1 - j,flip_member.mpr u,v.back⟩
  · intro i p
    simpa only [sub_sub_cancel] using s.twin (o.pins (1 - i) p)
  intro a m
  obtain ⟨i,j,n,u,v,x,y⟩ := o.sides (1 - a) m
  exact ⟨1 - i,1 - j,fun e => n (sub_right_inj.mp e),u.back,v.back,
    mt flip_member.mp x,mt flip_member.mp y⟩

theorem OptionAt.reverse (o : OptionAt L A) (s : Flip L) : OptionAt L (flipSet A) :=
  o.mirror s s

theorem OptionAt.reflect (o : OptionAt L A) (s : Flip L)
    (test : DisjointGaps A (flipSet A)) : Alternatives L :=
  ⟨A,flipSet A,o,o.reverse s,fun _ _ _ => test.choose⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
