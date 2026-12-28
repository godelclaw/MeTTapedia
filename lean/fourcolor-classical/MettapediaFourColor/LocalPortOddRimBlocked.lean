import MettapediaFourColor.LocalPortOddRimTarget

/-!
# Starts that leave neither pole directly fillable
-/
namespace FourColor.Augment.Local.Port.Dual.OddRim
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open FiniteBipyramid
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

def blocked (i : Index k) : Site k → Ink
  | .inl x => (if x = i ∨ x - (i+1) = 1 then 1 else 0,seam i x)
  | .inr _ => 0

theorem proper (i : Index k) : Vertex.Proper (polesOff k) (blocked i) := by
  have good (x : Index k) : blocked i (rim x) ≠ blocked i (rim (x+1)) := by
    intro eq
    have same := (one_seam i x).mp (congrArg Prod.snd eq)
    subst x
    have ne : i+1 ≠ i := by
      simpa only [cycle,finRotate_apply] using no_fixed (2 * k) i
    have val := congrArg Prod.fst eq
    simp [blocked,ne] at val
  rintro _ _ ⟨adj,⟨x,rfl⟩,⟨y,rfl⟩⟩
  rcases consecutive adj with rfl|rfl
  · exact good _
  exact (good _).symm

theorem all_colours (pos : 0 < k) (i : Index k) (a : Ink) :
    ∃ x, blocked i (rim x) = a := by
  have atOffset (j : Index k) (h : j.val + 1 < 2*k+3) :
      blocked i (rim (j + (i+1))) = (if j = 1 then 1 else 0,(j.val : F2)) := by
    have e : j + (i+1) ≠ i := by
      intro eq
      have z : j + 1 = 0 := by
        apply add_right_cancel (b := i)
        rw [add_assoc,add_comm 1 i,eq,zero_add]
      have r : (j+1).val = j.val + 1 := by rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt h]
      rw [z,Fin.val_zero] at r
      omega
    simp [blocked,e,seam]
  have atI : blocked i (rim i) = (1,0) := by
    have z := (one_seam i i).mpr rfl
    have t : seam i (i+1) = 0 := by simp [seam]
    simp [blocked,z,t]
  have split : a = (1,0) ∨ a = (0,0) ∨ a = (1,1) ∨ a = (0,1) :=
    (show ∀ x : Ink, x = (1,0) ∨ x = (0,0) ∨ x = (1,1) ∨ x = (0,1)
      by decide +kernel) _
  rcases split with rfl|rfl|rfl|rfl
  · exact ⟨_,atI⟩
  · exact ⟨_,(atOffset 0 (by simp)).trans (by simp)⟩
  · exact ⟨_,(atOffset 1 (by simp)).trans (by simp)⟩
  let j : Index k := ⟨3,by omega⟩
  have ne : j ≠ 1 := fun e => by
    have := congrArg Fin.val e
    simp [j] at this
  refine ⟨_,(atOffset j (by dsimp [j]; omega)).trans ?_⟩
  simp only [ne, ite_false]
  exact Prod.ext rfl (show ((3 : ℕ) : F2) = 1 by decide +kernel)

theorem no_extension (pos : 0 < k) (i : Index k) {p : Site k → Ink}
    (good : Vertex.Proper (FiniteBipyramid.graph (2 * k)) p)
    (same : ∀ x, p (rim x) = blocked i (rim x)) : False := by
  obtain ⟨x,eq⟩ := all_colours pos i (p (.inr false))
  exact good (BipyramidDarts.pole_adj (cycle (2 * k)) 0 (no_fixed _) false x)
    ((same x).trans eq).symm

end
end FourColor.Augment.Local.Port.Dual.OddRim
