import MettapediaFourColor.LocalPortBatchTarget
import MettapediaFourColor.LocalPortChamberPivot
import MettapediaFourColor.FiniteBipyramid

/-!
# An odd rim with one prescribed equal pair
-/
namespace FourColor.Augment.Local.Port.Dual.OddRim
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open FiniteBipyramid
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev Index (k : ℕ) := Fin (2*k+3)
abbrev Site (k : ℕ) := BipyramidDarts.Vertex (Index k)
abbrev rim (i : Index k) : Site k := .inl i

def polesOff (k : ℕ) : SimpleGraph (Site k) where
  Adj x y := (FiniteBipyramid.graph (2 * k)).Adj x y ∧
    (∃ i, x = rim i) ∧ (∃ j, y = rim j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem next (i : Index k) : (polesOff k).Adj (rim i) (rim (i+1)) := by
  refine ⟨⟨(4,i),rfl,?_⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
  exact congrArg rim (show cycle (2 * k) i = i+1 by simp only [cycle,finRotate_apply])

theorem consecutive {i j : Index k}
    (h : (FiniteBipyramid.graph (2 * k)).Adj (rim i) (rim j)) :
    i+1 = j ∨ j+1 = i := by
  obtain ⟨⟨l,x⟩,s,t⟩ := h
  change BipyramidDarts.source (cycle (2 * k)) (l,x) = Sum.inl i at s
  change BipyramidDarts.source (cycle (2 * k)) (BipyramidDarts.flip (l,x)) = Sum.inl j at t
  fin_cases l <;> simp only [BipyramidDarts.source, BipyramidDarts.flip, cycle,
    finRotate_apply, Sum.inl.injEq, reduceCtorEq] at s t
  · exact .inl (by rw [← s,t])
  · exact .inr (by rw [← t,s])

def seam (i x : Index k) : F2 := ((x - (i+1)).val : F2)

theorem one_seam (i x : Index k) : seam i x = seam i (x+1) ↔ x = i := by
  let y := x - (i+1)
  have succ : x+1 - (i+1) = y+1 := by dsimp [y]; abel
  have end_eq : y+1 = 0 ↔ x = i := by
    rw [← succ,sub_eq_zero,add_left_inj]
  have val : (y+1).val = (y.val+1) % (2*k+3) := by
    rw [Fin.val_add,Fin.val_one]
  unfold seam
  rw [succ,← end_eq]
  change ((y.val : F2) = ((y+1).val : F2)) ↔ y+1 = 0
  by_cases small : y.val + 1 < 2*k+3
  · rw [val,Nat.mod_eq_of_lt small,Nat.cast_add,Nat.cast_one]
    have nz : y + 1 ≠ 0 := by
      intro bad
      rw [bad,Fin.val_zero,Nat.mod_eq_of_lt small] at val
      omega
    exact iff_of_false ((show ∀ x : F2, x ≠ x+1 by decide +kernel) _) nz
  have last : y.val = 2*(k+1) := by have := y.isLt; omega
  have zero : y + 1 = 0 := by
    apply Fin.ext
    rw [val,show y.val + 1 = 2*k+3 by omega,Nat.mod_self,Fin.val_zero]
  rw [zero,last]
  simp [show (2 : F2) = 0 by decide +kernel]

end
end FourColor.Augment.Local.Port.Dual.OddRim
