import Mettapedia.Combinatorics.WitnessRigidity.LayerTransportRemove

/-!
# Two ways to lose a fixed amount from the maximum saving
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport ObservationLaw
open scoped Classical


variable {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {d : I → X → Y → ℝ}

theorem lose_private (hp : Law p) (hq : Law q) (hd : ∀ i, UnitPrice (d i))
    (hk : 1 < Fintype.card I) (j : I) :
    saving d p q ≤ (Fintype.card I : ℝ)-1-value p q (d j) := by
  obtain ⟨a,b,hn⟩ := Fintype.one_lt_card_iff.mp hk
  obtain ⟨i,hi⟩ : ∃ i : I, j ≠ i := if h : j = a then ⟨b,h ▸ hn⟩ else ⟨a,h⟩
  have hh := single_le_sum (f := fun i => value p q (d i))
    (fun k _ => value_nn hp hq (fun x y => (hd k x y).1))
    (mem_erase.mpr ⟨hi,mem_univ _⟩)
  rw [saving_formula,← sum_erase_add _ _ (mem_univ i)]
  linarith [choose_one hp hq hd i]

theorem lose_common (hp : Law p) (hq : Law q) (hd : ∀ i, UnitPrice (d i))
    {i j : I} (hne : j ≠ i) {π} (hj : Joint p q π) (hi : cost π (d i) = 0)
    {t : ℝ} (hh : cost π (d j) ≤ 1 - t) :
    saving d p q ≤ (Fintype.card I : ℝ)-1-t := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
  have he := mem_erase.mpr ⟨hne,mem_univ _⟩
  have hu : cost π (price d) ≤ (Fintype.card I : ℝ)-1-t := by
    rw [price,cost_total,← sum_erase_add _ _ (mem_univ i),one_mul,hi,add_zero]
    simp only [one_mul]
    have hs := sum_le_sum (s := (univ.erase i).erase j) (fun k _ => cost_le_one hp hj (hd k))
    have ht : ∑ _ ∈ univ.erase i, (1:ℝ) = (Fintype.card I : ℝ)-1 := by
      simp [card_erase_of_mem,Nat.cast_sub (show 1 ≤ Fintype.card I from hn)]
    rw [← sum_erase_add _ _ he] at ht ⊢
    linarith
  rw [saving_formula]
  exact (sub_le_self _ (sum_nonneg fun k _ => value_nn hp hq
    (fun x y => (hd k x y).1))).trans ((value_le hp hq hj _).trans hu)

omit [Fintype X] in
theorem Counts.lower {m : ℕ} (h : Counts m p) (hm : 0 < m) {x : X} (hx : 0 < p x) :
    1 / (m:ℝ) ≤ p x := by
  have hn : (0:ℝ) < m := by positivity
  obtain ⟨a,ha⟩ := h x
  have hp : (0:ℝ) < a := ha ▸ mul_pos hn hx
  have hp' : 0 < a := by exact_mod_cast hp
  rw [div_le_iff₀' hn,ha]
  exact_mod_cast hp'

end Mettapedia.Combinatorics.WitnessRigidity.LayerTransport
