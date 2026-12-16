import Mettapedia.Combinatorics.WitnessRigidity.ReadOrder

/-!
# Every ordering pays for the repeated checked labels

The first cut with two distinct checked labels already requires three
states. If more than twice r checked labels repeat, take the cut where
the number of repeated labels seen first exceeds r. One of them is
shared, and both sides can read at least r other checked labels.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
  {D : CopyMap ι J} {M H B : Finset J} {o : ι → ℕ} {a : F}
  {j : J} {i : ι} {r n : ℕ}

def orderBound (D : CopyMap ι J) (M H : Finset J) (a : F) (o : ι → ℕ) (r : ℕ) : Prop :=
  ∀ n : ℕ, ternaryWidth M H (seen D o n) (remaining D o n) a ≤ r

/-- The optimum for a check on at least four labels, as a function
of the number of checked labels that occur more than once. -/
def threshold (r : ℕ) := if r ≤ 2 then 3 else if r ≤ 4 then 4 else 6

theorem orderBound.three (h : orderBound D M H a o r) (hd : D.Covers M) (hH : H ⊆ M)
    (hk : 4 ≤ H.card) (ho : Function.Injective o) : 3 ≤ r := by
  have hc : D.Covers H := fun j hj => hd j (hH hj)
  obtain ⟨n,j,_,_,_,he⟩ := first_label hc ho (r := 1) (by omega)
  have he' : 2 ≤ (remaining D o (n+1) ∩ H).card := by
    refine le_trans ?_ (card_le_card (unseen_right hc _ _))
    rw [card_sdiff_of_subset inter_subset_right,he]
    omega
  exact (ternaryWidth.three (seen_cover hd o _) hH he.ge he' hk _).trans (h (n+1))

theorem orderBound.shared {t : ℕ} (h : orderBound D M H a o r) (hd : D.Covers M)
    (hH : H ⊆ M) (hk : t+3 ≤ H.card) (ho : Function.Injective o)
    (hp : 0 < t) (ht : 2*t < (repeated D H).card) :
    2 * min 3 (t+1) ≤ r := by
  obtain ⟨n,j,hj,hT,hS,hl,hr⟩ := repeated_cut hd hH ho ht
  exact (ternaryWidth.split (seen_cover hd o n) hH hj hT hS hl hr hp hk _).trans (h n)

theorem orderBound.lower (h : orderBound D M H a o r) (hd : D.Covers M) (hH : H ⊆ M)
    (hk : 4 ≤ H.card) (ho : Function.Injective o) :
    threshold (repeated D H).card ≤ r := by
  unfold threshold
  split
  · exact h.three hd hH hk ho
  split
  · exact h.shared (t := 1) hd hH hk ho (by decide) (by omega)
  · have hle : (repeated D H).card ≤ H.card := card_filter_le _ _
    exact h.shared (t := 2) hd hH (by omega) ho (by decide) (by omega)

end Mettapedia.Combinatorics.WitnessRigidity
