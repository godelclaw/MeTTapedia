import MettapediaFourColor.LocalPortFloodExtra

/-!
# An open chain of four seams on the decagon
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

def EvenSite (i : Fin 10) := i.val % 2 = 0

def Chain (x i : Fin 10) := EvenSite i ∧ i ≠ x

theorem even_spaced : Layout.Spaced {i | EvenSite i} := by
  unfold Layout.Spaced
  simp only [Set.mem_ofPred_eq,EvenSite]
  decide +kernel

theorem even_first : First decagon EvenSite := by
  unfold First Twin Layout.Joined Near EvenSite
  decide +kernel

theorem even_double (x : Fin 10) (e : EvenSite x) : Twin decagon x := by
  revert x
  unfold Twin Layout.Joined EvenSite
  decide +kernel

theorem chain_first {x} (e : EvenSite x) : First decagon (Chain x) := by
  revert x
  unfold First Twin Layout.Joined Near Chain EvenSite
  decide +kernel

theorem chain_paths (x) : Paths decagon (Chain x) := by
  have P : Paths decagon EvenSite := by
    unfold Paths Quick Layout.Joined Arc Near EvenSite
    decide +kernel
  exact fun _ a _ b n => P _ a.1 _ b.1 n

theorem chain_rank {x} (e : EvenSite x) : Order (Chain x) (fun i => (i-x).val) := by
  revert x
  unfold Order Forward Chain Near EvenSite
  decide +kernel

end Flood

end
end FourColor.Augment.Local.Port.Height
