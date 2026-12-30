import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthPrice

/-!
# An affine family with all pair distances in the middle fifth
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory
open scoped Classical

noncomputable section

variable {I J R L : Type*} [Fintype I] [Fintype R]
variable {m b k : ℕ} {x y z : Bits I}

theorem choose_rows (I R : Type*) [Fintype I] [Fintype R]
    (hi : Fintype.card I = b) (hb : 0 < b) (hr : Fintype.card R = 200*b) :
    ∃ u : R → Row I, ∀ x y, x ≠ y → ∀ d, count u x y d < 120*b := by
  let Ω := R → Row I
  let Z := Bits I × Bits I × Bool
  have ht : (∑ u : Ω, ∑ z : Z, loadPair u z) <
      Fintype.card Ω * (6^120*4^80)^b := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum (s := (univ : Finset Z)) fun z _ => total R z)
    rw [sum_const,card_univ,smul_eq_mul,← mul_assoc,hr]
    rw [mul_comm _ (Fintype.card (R → Row I))]
    have hc : Fintype.card Z = 2^b * (2^b * 2) := by simp [Z,Bits,hi]
    rw [hc]
    exact Nat.mul_lt_mul_of_pos_left (numeric hb) Fintype.card_pos
  by_contra! h
  apply ht.not_ge
  have hh (u : Ω) : (6^120*4^80)^b ≤ ∑ z : Z, loadPair u z := by
    obtain ⟨x,y,hxy,d,he⟩ := h u
    have := single_le_sum (s := univ) (f := loadPair u) (fun _ _ => Nat.zero_le _)
      (mem_univ (x,y,d))
    apply le_trans _ this
    simpa only [loadPair,ite_eq_right hxy] using large_price hr he
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := (univ : Finset Ω)) fun u _ => hh u

def positions (f g : Bits J) [Fintype J] := univ.filter fun j => f j ≠ g j

def dist [Fintype J] (f g : Bits J) := (positions f g).card

def Middle [Fintype J] (c : Bits I → Bits J) (k : ℕ) :=
  Fintype.card J = 5*k ∧ ∀ x y, x ≠ y → 2*k < dist (c x) (c y) ∧ dist (c x) (c y) < 3*k

def copies (u : R → Row I) (L : Type*) (x : Bits I) : Bits (R × L) :=
  fun q => out (u q.1) x

theorem distance [Fintype L] (u : R → Row I) (x y : Bits I) :
    dist (copies u L x) (copies u L y) = count u x y false * Fintype.card L := by
  have he : positions (copies u L x) (copies u L y) =
      (univ.filter fun r => same x y (u r) = false) ×ˢ (univ : Finset L) := by
    ext q
    rw [positions,mem_filter,mem_product,mem_filter]
    simp [copies,same]
  rw [dist,he,card_product,card_univ]
  rfl

theorem middle [Fintype L] (u : R → Row I) (hr : Fintype.card R = 200*b)
    (hl : Fintype.card L = b) (hb : 0 < b) (hu : ∀ x y, x ≠ y → ∀ d, count u x y d < 120*b) :
    Middle (copies u L) (40*b*b) := by
  refine ⟨by rw [Fintype.card_prod,hr,hl];ring,?_⟩
  intro x y he
  have hf := hu x y he false
  have ht := hu x y he true
  have ha : count u x y false + count u x y true = 200*b := by
    simpa only [count,card_univ,Bool.not_eq_false,hr] using
      card_filter_add_card_filter_not (s := univ) (fun r => same x y (u r) = false)
  rw [distance,hl]
  constructor
  · rw [show 2*(40*b*b) = 80*b*b by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hb
  · rw [show 3*(40*b*b) = 120*b*b by ring]
    exact Nat.mul_lt_mul_of_pos_right hf hb

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
