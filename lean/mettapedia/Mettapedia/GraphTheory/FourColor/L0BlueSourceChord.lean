import Mettapedia.GraphTheory.FourColor.L0BlueSourcePatch
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! # Every colour-compatible source return splits the boundary

A possible return joins the old path tip to one of four cap contacts.
The exact rotation leaves two other exposed contacts in different facial
orbits. The calculation is confined to the thirty-nine source darts.
-/
namespace Mettapedia.GraphTheory.FourColor.L0BlueSourceChord

open Equiv Equiv.Perm L0BlueSourcePatch OpenTangleMarkedFace
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def chordPhi (r : Fin 4) : Perm D :=
  openPhi piece * swap (.inr (r.castLE (by decide))) (.inr 6)

def other (r : Fin 4) : Fin 9 := ⟨r.val+1,by omega⟩

theorem checked : ∀ r : Fin 4, ∀ n : Fin 39,
    ((chordPhi r)^n.val) (.inr 7) ≠ .inr (other r) := by decide +kernel

/-- The finite check excludes every power, using the finite support bound. -/
theorem different_orbits (r : Fin 4) :
    ¬ (chordPhi r).SameCycle (.inr 7) (.inr (other r)) := by
  intro same
  have ne : (7 : Fin 9) ≠ other r := by simp only [other,ne_eq,Fin.ext_iff];omega
  have moved : .inr 7 ∈ (chordPhi r).support := by
    apply mem_support.mpr
    intro fixed
    exact ne (Sum.inr_injective (same.eq_of_left fixed))
  obtain ⟨n,lt,eq⟩ := same.exists_pow_eq_of_mem_support moved
  have size : ((chordPhi r).cycleOf (.inr 7)).support.card ≤ 39 :=
    le_trans (Finset.card_le_univ _) (by decide)
  exact checked r ⟨n,lt.trans_le size⟩ eq

end
end Mettapedia.GraphTheory.FourColor.L0BlueSourceChord
