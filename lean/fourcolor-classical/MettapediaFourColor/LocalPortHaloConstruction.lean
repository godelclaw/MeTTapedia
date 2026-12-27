import MettapediaFourColor.LocalPortHaloCollapse

/-!
# Mixing the two operations in either order

A block chain and a capped antiprism both start without a
catalogue certificate. After that, a step can add disks or lift
the sides of blank triangles. The smaller graph itself has to
be supplied in the hierarchy. No list of colours is an input.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece

open Islands.Sides
variable {V : Type} {G : SimpleGraph V}

inductive Construct : {V : Type} → SimpleGraph V → Prop
  | cap {V : Type} {G : SimpleGraph V} (base : Capped G) : Construct G
  | tube {V : Type} {G : SimpleGraph V} {n k}
      (read : G →g chain (FiniteAntiprism.cycle n) k) : Construct G
  | sides {V : Type} {G : SimpleGraph V} {A : V → Prop} {x : V}
      (hit : pins G A x) (ok : Islands.Sides.Rim G A ∨ Islands.Sides.Fork G A)
      (below : Construct (coarse G A)) :
      Construct G
  | disks {V J : Type} {L : J → Type} {G : SimpleGraph V}
      {rot : ∀ j, Equiv.Perm (L j)} {t : ∀ j, Place (L j) → V}
      (someDisk : Nonempty J) (frame : Pack G rot t) (con : G.Connected)
      (below : Construct (G.map (collapse t))) : Construct G

theorem Construct.colour [fin : Finite V] (hit : Construct G) : paintable G := by
  revert fin
  induction hit with
  | cap base => intro; exact base.colour
  | @tube _ _ n k read =>
    intro
    obtain ⟨p,h⟩ := chain_colour n k
    exact ⟨fun v => p (read v),fun _ _ e => h (read.map_adj e)⟩
  | sides _ ok _ ih => intro; exact Islands.Sides.descend ok ih
  | disks _ frame con _ ih => intro; exact frame.descend con ih

theorem Construct.enlarge (h : Layers G) : Construct G := by
  induction h with
  | cap b => exact .cap b
  | peel h s _ ih => exact .sides h s ih
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
