import Mettapedia.Combinatorics.WitnessRigidity.LabelPartition

/-!
# A large cell and many independent chances to see each label
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {Ω Ξ Y H L : Type*} [Fintype Ω] [Fintype H]
variable {p : Ω → Y → H} {g : Ξ → Y → L} {s h q t : ℕ}

/-- The good cells carry at least half the nominal load. -/
def heavy (p : Ω → Y → H) (S : Finset Y) (w : Ω) := (small p S w)ᶜ

omit [Fintype Ω] in
theorem heavy_iff {S : Finset Y} {w : Ω} {i : H} :
    i ∈ heavy p S w ↔ S.card ≤ 2 * Fintype.card H * hits p S i w := by
  simp [heavy,small]

theorem Collisions.scarce [Nonempty H] (hc : Collisions p) (S : Finset Y)
    (ht : 2*t ≤ Fintype.card H) :
    S.card * (∑ w, tick ((heavy p S w).card < t)) ≤
      8 * Fintype.card H * Fintype.card Ω := by
  have he (w : Ω) : Fintype.card H * tick ((heavy p S w).card < t) ≤
      2 * (small p S w).card := by
    by_cases hw : (heavy p S w).card < t
    · rw [tick_true hw,mul_one]
      rw [heavy,card_compl] at hw
      omega
    · simp [hw]
  have hh := sum_le_sum (s := univ) (fun w _ => he w)
  rw [← mul_sum,← mul_sum] at hh
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := H))
  nlinarith only [Nat.mul_le_mul_left S.card hh,hc.thin S]

def cell (p : Ω → Y → H) (S : Finset Y) (w : Ω) (i : H) :=
  S.filter (fun y => p w y = i)

omit [Fintype Ω] [Fintype H] in
theorem cell_size (p : Ω → Y → H) (S : Finset Y) (w : Ω) (i : H) :
    (cell p S w i).card = hits p S i w :=
  tick_sum.symm

def splitLabel (p : Ω → Y → H) (g : Ξ → Y → L) (z : Ω × (H → Ξ)) (y : Y) :=
  g (z.2 (p z.1 y)) y

variable [Fintype Ξ]

omit [Fintype Ω] in
theorem cell_loss (hg : Regular g q) (hq : 0 < q)
    {w : Ω} {S : Finset Y} {i : H} (hi : i ∈ heavy p S w) (a : L) :
    S.card * (∑ u, tick (hits g (cell p S w i) a u = 0)) ≤
      2 * Fintype.card H * q * Fintype.card Ξ := by
  have hh := heavy_iff.mp hi
  rw [← cell_size] at hh
  apply (Nat.mul_le_mul_right _ (hh.trans
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ q)))).trans
  rw [mul_assoc, mul_assoc (2 * Fintype.card H)]
  exact Nat.mul_le_mul_left _ (miss_bound hg hq _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
