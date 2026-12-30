import Mettapedia.Combinatorics.WitnessRigidity.ReadProductLoss
import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCoin
import Mettapedia.Combinatorics.WitnessRigidity.PrivateWidth

/-!
# Exponential decay of the dimension of large coordinate faces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PortLine
open Finset CrossRead PrivateFaces Priced Real ReadProduct FiniteCoupling Concentration
open scoped Classical

noncomputable section

open scoped BigOperators

variable {A L X Y : Type*} [Fintype A] [Fintype L] {l : ℕ}

def Large (l m n : ℕ) := 1536*l + 3*m < 512*n

def faces (A : Type*) [Fintype A] (l : ℕ) : Finset (Finset A) :=
  univ.filter (fun S => Large l (Fintype.card A) S.card)

theorem enough (b : L) {z : A → L} (hz : z ∈ basis (faces A l) (fun _ => b)) :
    Large l (Fintype.card A) (FiniteCoupling.count (· = b) univ z) := by
  obtain ⟨S,hS,he⟩ := basis_iff.mp hz
  have hh : S ⊆ univ.filter (fun i => z i = b) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,he i hi⟩
  exact lt_of_lt_of_le (mem_filter.mp hS).2 (Nat.mul_le_mul_left _ (card_le_card hh))

theorem scarce (b : L) (hq : Fintype.card L = 256) :
    2^l * (basis (faces A l) (fun _ => b)).card < Fintype.card (A → L) := by
  let E := basis (faces A l) (fun _ => b)
  have : Nonempty L := ⟨b⟩
  apply lt_of_not_ge
  intro h
  have hp : 0 < 2^l * E.card := Fintype.card_pos.trans_le h
  have ne : Nonempty ↥E := nonempty_coe_sort.mpr (card_pos.mp (Nat.pos_of_mul_pos_left hp))
  have hr : Restricted (fun z : E => z.val) ((2:ℝ)^l) := by
    apply injective_restriction Subtype.val_injective
    rw [Fintype.card_coe]
    exact_mod_cast h
  have hd : ∀ i : A, (ReadProduct.touches (fun j => {j}) i).card ≤ 1 := by
    intro i
    apply card_le_one.mpr
    intro j hj k hk
    simp [ReadProduct.touches] at hj hk
    exact hj.symm.trans hk
  have he := hr.loss (by positivity) (by decide : 0 < 1) hd
    (p := fun j x => x j = b) (fun j x z hh => by dsimp only; rw [hh j (mem_singleton_self j)])
    (-log (3/2))
  have hb : prob (· = b) = 1/256 := by
    have hh : (univ.filter (· = b)) = {b} := by ext; simp
    rw [prob_card,hh,card_singleton,hq]; norm_num
  have hh : (𝔼 x : A → L, ∑ i, hit (x i = b)) = Fintype.card A * (1/256 : ℝ) := by
    simpa only [count_real,hb,card_univ] using mean_count (· = b) (univ : Finset A)
  rw [hh,neg_neg,exp_log (by norm_num : (0:ℝ) < 3/2),log_pow] at he
  let g (z : E) := ∑ i, hit (z.val i = b)
  have hc : 1536*(l:ℝ) + 3*Fintype.card A < 512 * (𝔼 z, g z) := by
    have hall (z : E) : 1536*(l:ℝ) + 3*Fintype.card A < 512*g z := by
      have hh := enough b z.property
      unfold Large at hh
      unfold g
      rw [← count_real (· = b)]
      exact_mod_cast hh
    rw [mul_expect]
    obtain ⟨z⟩ := ne
    exact lt_expect (fun y _ => (hall y).le) ⟨z,mem_univ _,hall z⟩
  have hl : 1/3 ≤ log (3/2) := by
    have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/2)⁻¹)
    rw [log_inv] at hu
    norm_num at hu
    linarith
  have hx : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hn : 0 ≤ 𝔼 z, g z := expect_nonneg fun _ _ => sum_nonneg fun _ _ => hit_nonneg _
  unfold g at *
  linarith only [he,hc,mul_le_mul_of_nonneg_right hl hn,
    mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg l)]

end

end Mettapedia.Combinatorics.WitnessRigidity.PortLine
