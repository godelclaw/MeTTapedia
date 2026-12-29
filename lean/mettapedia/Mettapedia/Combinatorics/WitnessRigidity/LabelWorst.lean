import Mettapedia.Combinatorics.WitnessRigidity.LabelScale

/-!
# One fixed adversarial column for every finite randomness law
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {g : Y → L} {S T : Finset Y}

open CrossMass

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {h : Ω → Y → L}

variable [Fintype L]

theorem worst [Nonempty Y] (hd : Fintype.card L ∣ Fintype.card Y)
    (hq : 2 ≤ Fintype.card L) (hm : Distribution μ) (h : Ω → Y → L) :
    ∃ T : Finset Y, min (Fintype.card Y : ℝ)
      (Fintype.card L * Real.log (Fintype.card L)) / 8 < loss μ h T := by
  let m := (Fintype.card Y : ℝ)
  let q := (Fintype.card L : ℝ)
  let z := min m (q * Real.log q) / 4
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
  have hq' : 2 ≤ q := by unfold q;exact_mod_cast hq
  have hz : 0 ≤ z := div_nonneg (le_min hp.le
    (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))) (by norm_num)
  have he := Nat.floor_le hz
  have hf := Nat.lt_floor_add_one z
  have hs : 4 * (⌊z⌋₊:ℝ) ≤ min m (q * Real.log q) := by unfold z at *;linarith
  obtain ⟨hl,hr⟩ := le_min_iff.mp hs
  have hn : ⌊z⌋₊ < Fintype.card Y := by
    have hh : (⌊z⌋₊:ℝ) < m := by linarith
    unfold m at hh
    exact_mod_cast hh
  have hu : (univ : Finset Y).card = Fintype.card Y := card_univ
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show ⌊z⌋₊ ≤ (univ : Finset Y).card by omega)
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (show ⌊z⌋₊+1 ≤ (univ : Finset Y).card by omega)
  have : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨g,hg⟩ := balanced_exists (Y := Y) (L := L)
  have hh := quarter_lower hg hd hq' (show T.card = S.card+1 by omega)
    (by rw [hS];exact hl) (by rw [hS];exact hr)
  obtain ⟨σ,hσ⟩ := adversary hg hm h T
  refine ⟨_,lt_of_lt_of_le ?_ (hh.trans hσ)⟩
  rw [hT,Nat.cast_add,Nat.cast_one]
  change min m (q * Real.log q) / 8 < _
  unfold z at hf
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
