import MettapediaFourColor.GrownCapFoldData

/-! Exact pair and overlap charts supply structural colouring histories
and native witnesses without further finite checks of colouring inputs. -/

namespace FourColor.GrownCapFolds

open SimpleGraph Mettapedia.GraphTheory.FourColor
open Mettapedia.GraphTheory.Kempe.OrderedElimination
open Mettapedia.GraphTheory.Kempe.Identification
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate
open GrownCapGeometry

/-- The only joint compatibility condition is the identified pair's actual
colour equality. All other original vertices retain their own value. -/
theorem compatible {α : Type*} (f : Fin 5) (C : cap.Coloring α)
    (same : C (left f) = C (right f)) : (quotient f).Compatible C := by
  have retained (v : Fin 76) : C (representative f (project f v)) = C v := by
    rcases fibres_checked (f,v) with h | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact congrArg C h
    · exact (congrArg C hx).trans (same.trans (congrArg C hy).symm)
    · exact (congrArg C hx).trans (same.symm.trans (congrArg C hy).symm)
  intro u v h
  change project f u = project f v at h
  exact (retained u).symm.trans ((congrArg (fun x => C (representative f x)) h).trans (retained v))

theorem frame_connected (f : Fin 5) (C D : cap.Coloring Color)
    (hC : C (left f) = C (right f)) (hD : D (left f) = D (right f)) :
    D ∈ cap.KempeClosure C :=
  (quotient f).connected_fibre
    (fun X Y => forward_connected (upper f)
      (fun v s => higher_checked (f,(v,s))) (by decide +kernel) X Y)
    C D (compatible f C hC) (compatible f D hD)

/-- One greedy witness on a simultaneous identification supplies both
frame equalities on the same genuine original colouring. -/
theorem joint_witness (j : Fin 4) :
    ∃ C : cap.Coloring Color,
      C (left (joinLeft j)) = C (right (joinLeft j)) ∧
      C (left (joinRight j)) = C (right (joinRight j)) := by
  obtain ⟨D⟩ := forward_colourable (α := Color) (jointUpper j)
    (fun v s => joint_higher (j,(v,s))) (by decide +kernel)
  exact ⟨D.comp (jointProjection j),
    congrArg D (joint_pairs j).1,congrArg D (joint_pairs j).2⟩

/-- A native original witness is constructed from the fifth frame's order.
No source colouring or complete Four Colour theorem is assumed. -/
theorem native_witness :
    ∃ C : cap.Coloring Color, C (left 4) = C (right 4) := by
  obtain ⟨D⟩ := forward_colourable (α := Color) (upper 4)
    (fun v s => higher_checked (4,(v,s))) (by decide +kernel)
  exact ⟨D.comp (projection 4),congrArg D (pair_checked 4)⟩

end FourColor.GrownCapFolds
