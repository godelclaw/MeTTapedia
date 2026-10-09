import MettapediaFourColor.GrownCapRows

/-! The exact coned rows supply the planar collar for every input colouring.
The symbolic consumer introduces no further geometry or colouring table. -/

namespace FourColor.GrownCapGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.Kempe.AnnularFoldSelection
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

def collar : FacialComponentBoundary.Collar cap rotation 4 where
  centre := 76
  read := read
  read_injective := Fin.castSucc_injective 76
  outside := by
    intro v same
    exact (Nat.ne_of_lt v.isLt) (congrArg Fin.val same)
  port := port
  port_injective := by decide +kernel
  edge := by decide +kernel
  turn := by
    intro i j h
    apply Dart.ext
    exact turns i j h

def inner : Fin 3 → Fin 76 := ![1,0,3]
def cells : Cells cap where
  outer := port
  inner := inner
  rim := by decide +kernel
  spokes := by decide +kernel
  inner_edges := by decide +kernel

/-- The grown face graph really defeats the earlier three-neighbour order. -/
theorem minimum_four : ∀ v : Fin 76, 4 ≤ (capStar v).length := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

/-- Every input colouring admits a useful neighbour identification after
at most one actual component switch. No input pattern is assumed. -/
theorem every_input_selects {α : Type*} [Fintype α] [DecidableEq α]
    (small : Fintype.card α ≤ 4) (C : cap.Coloring α) :
    ∃ D : cap.Coloring α, ∃ h : History C D, h.length ≤ 1 ∧ cells.Foldable D :=
  AnnularFoldGeometry.select collar cells (fun _ => rfl)
    cyclic connected planar small C

end FourColor.GrownCapGeometry
