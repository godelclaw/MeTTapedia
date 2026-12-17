import MettapediaFourColor.LocalPolarFaces

/-! A five-edge budget seen from one pole -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

abbrev Slot := Bool × T
abbrev Bits := Slot → Bool

def wt (w : Bits) := (Finset.univ.filter fun a => w a = true).card
def both (w : Bits) := (Finset.univ.filter fun j : T =>
  w (false,j) = true ∧ w (true,j) = true).card
def splitRungs (z : Bits) := (Finset.univ.filter fun j : T => z (false,j) ≠ z (true,j)).card
def changes (w z : Bits) := (Finset.univ.filter fun a => w a ≠ z a).card

def outBits (z : Bits) : Bits
  | (false,j) => z (true,j)
  | (true,j) => z (false,j+1)

theorem weight (z : Bits) :
    wt z = ∑ j : T, ((if z (true,j) then 1 else 0) +
      (if z (false,j) then 1 else 0)) := by
  simp only [wt,Finset.card_filter,Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib]

theorem reindex (z : Bits) : wt (outBits z) = wt z := by
  rw [weight,weight]
  simp only [outBits,Finset.sum_add_distrib]
  rw [add_comm]
  exact congrArg (_ + ·) (Fintype.sum_equiv (Equiv.addRight (1 : T)) _ _ (by intros; rfl))

theorem rung_count (z : Bits) : wt z = 2 * both z + splitRungs z := by
  rw [weight,both,splitRungs,Finset.card_filter,Finset.card_filter,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases a : z (true,j) <;> cases b : z (false,j) <;> decide

theorem separated (z : Bits) (h : wt z = 2) (f : both z = 1) : both (outBits z) = 0 := by
  simp only [weight,both,Finset.card_filter,T,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,outBits,Fin.succ_zero_eq_one] at h f ⊢
  norm_num [Fin.reduceAdd] at h f ⊢
  grind

theorem tariff (w z : Bits) :
    wt w ≤ changes w z + wt z ∧
    wt w + wt z ≤ changes w z + splitRungs z + wt z + 2 * both w := by
  have grow : wt w ≤ changes w z + wt z := by
    simp only [wt,changes,Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    cases w i <;> cases z i <;> decide
  refine ⟨grow,?_⟩
  suffices splitRungs w ≤ changes w z + splitRungs z by
    have := rung_count w
    omega
  simp only [splitRungs,changes,Finset.card_filter,Fintype.sum_prod_type,
    Fintype.sum_bool,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  cases w (true,i) <;> cases w (false,i) <;> cases z (true,i) <;>
    cases z (false,i) <;> decide

/-- Prefix size and available pairs of incoming marks, with the
exposed ends of the prefix counted against the cut budget. -/
def Bound (c a : ℕ) (w : Bits) : Prop :=
  (c = 0 ∧ a = 0 ∧ wt w = 0) ∨
  (c = 3 ∧ a ≤ 1 ∧ both w = 0) ∨
  (c = 4 ∧ a ≤ 2 ∧ both w = 0) ∨
  (c = 5 ∧ a ≤ 3 ∧ both w ≤ 1) ∨
  (c = 5 ∧ a ≤ 5 ∧ both w = 0) ∨
  5 < c


theorem nil_cost (w z : Bits) (h : wt w = 0) : changes w z = wt z := by
  have a : ∀ i, w i = false := by
    intro i
    by_contra! e
    have : 0 < (Finset.univ.filter fun a => w a = true).card := Finset.card_pos.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using e⟩⟩
    exact this.ne' h
  simp [changes,wt,a]

theorem Bound.step {a c : ℕ} {w : Bits} (h : Bound (c + wt w) a w) (z : Bits) :
    Bound (c + changes w z + splitRungs z + wt (outBits z)) (a + wt z) (outBits z) := by
  have g := tariff w z
  have e := rung_count z
  have f := rung_count (outBits z)
  have r := reindex z
  have p := separated z
  have u : wt w = 0 → changes w z = wt z := nil_cost w z
  unfold Bound at h ⊢
  rcases h with h|h|h|h|h|h
  · have x := u h.2.2
    rcases (show wt z = 0 ∨ wt z = 1 ∨ wt z = 2 ∨ 3 ≤ wt z by omega) with z0|z1|z2|z3 <;> omega
  all_goals omega

end
end FourColor.Augment.Local.Polar
