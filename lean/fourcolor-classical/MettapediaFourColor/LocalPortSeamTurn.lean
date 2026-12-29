import MettapediaFourColor.LocalPortTrade

/-!
# Consecutive seams at the ends of a switch

Read a seam and a hat alternately. A turn is a change between
successive seams. Switching one pair of colours along an interval
cannot add turns except at its endpoints.
-/
namespace FourColor.Augment.Local.Port.Dual.RingWalk
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {n : ℕ} [NeZero n] {w : Word (2 * n)} {i j k : Fin n}

def seam (i : Fin n) : Fin (2 * n) := ⟨2*i.val,by omega⟩
def hat (i : Fin n) : Fin (2 * n) := ⟨2*i.val+1,by omega⟩

omit [NeZero n] in
theorem positions (t : Fin (2 * n)) : ∃ i : Fin n, t = seam i ∨ t = hat i := by
  refine ⟨⟨t.val/2, by omega⟩,?_⟩
  simp only [seam,hat,Fin.ext_iff]
  omega

def turns (w : Word (2 * n)) :=
  Finset.univ.filter fun i : Fin n => w (seam i) ≠ w (seam (i+1))

theorem mem_turns : i ∈ turns w ↔ w (seam i) ≠ w (seam (i+1)) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem successor (j : Fin n) :
    (j+1).val = if j.val + 1 = n then 0 else j.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [Fin.val_add_one]
    simp only [Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

theorem edge (i : Fin n) :
    seam i + 1 = hat i ∧ hat i + 1 = seam (i+1) := by
  constructor
  · exact Fin.ext (Fin.val_add_one_of_lt' (by simp only [seam]; omega))
  · have l := successor (hat i)
    have r := successor i
    simp only [seam,hat,Fin.ext_iff] at *
    split_ifs at * <;> omega

theorem sides {h : Fin (2 * n)} (along : h = hat j ∨ h = seam j)
    (a : i ≠ k) (b : j ≠ k) :
    between (hat i) h (seam k) ↔ between (hat i) h (seam (k+1)) := by
  have t := successor k
  rcases along with rfl|rfl <;>
    simp only [between,hat,seam,Fin.lt_def,Fin.le_def] at * <;>
    split_ifs at * <;> omega

theorem ends {h : Fin (2 * n)} (along : h = hat j ∨ h = seam j)
    (ne : i ≠ j) :
    ¬ (between (hat i) h (seam i) ↔ between (hat i) h (seam (i+1))) := by
  have t := successor i
  rcases along with rfl|rfl <;>
    simp only [between,hat,seam,Fin.lt_def,Fin.le_def] at * <;>
    split_ifs at * <;> omega

end
end FourColor.Augment.Local.Port.Dual.RingWalk
