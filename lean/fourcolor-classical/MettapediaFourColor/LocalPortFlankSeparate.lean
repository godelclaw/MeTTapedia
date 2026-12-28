import MettapediaFourColor.LocalPortFlankField

/-!
# Three unrestricted routes cannot share a target
-/
namespace FourColor.Augment.Local.Port.Dual.Flank
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber.Layer.Batch
noncomputable section
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open FiniteAntiprism
open Crown (ink)

theorem spoke (i : Fin 5) : full.Adj (top i) north := ⟨(1,i),rfl,rfl⟩

theorem consecutive (i : Fin 5) : full.Adj (top i) (top (i+1)) :=
  ⟨(4,i),rfl,by revert i; decide +kernel⟩

theorem separate (q : Site → Ink) (target : Vertex.Proper full q)
    (all : ∀ i, reaches i q) : False := by
  have marks (i : Fin 3) := flanks (pos i) (initial i) (all i)
  have mid : q (top 0) = q (top 2) := ((marks 1).mp (by decide +kernel)).symm
  have far : q (top 1) ≠ q (top 4) :=
    fun h => (show start 0 (top 1) ≠ start 0 (top 4) by decide +kernel) ((marks 0).mpr h)
  have near : q (top 1) ≠ q (top 3) :=
    fun h => (show start 2 (top 3) ≠ start 2 (top 1) by decide +kernel) ((marks 2).mpr h.symm)
  exact rim target (spoke 0) (spoke 1) (spoke 3) (consecutive 0) (consecutive 2)
    (consecutive 3) (consecutive 4) mid near far (spoke 4)

end
end FourColor.Augment.Local.Port.Dual.Flank
