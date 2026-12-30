import Mettapedia.Combinatorics.WitnessRigidity.PairGroundCharges

/-!
# A quantitative refinement of the nonuniform set pairs inequality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PairGround
open Finset PersistentProbe
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F F₀ : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}
variable {K : I → ((I → ℕ) → ℝ) → ℝ} {q w : I → ℕ}

theorem scale (h : Average F) (a : ℕ) (g : (I → ℕ) → ℝ) :
    F (fun w => (a:ℝ) * g w) = a * F g := by
  induction a with
  | zero => simp [h.const]
  | succ a ih =>
    simp only [Nat.cast_succ,add_mul,one_mul]
    rw [h.plus,ih]

theorem budget (h : Rows G C t D) (n : ℕ) (w : I → ℕ) :
    (∑ A ∈ G, amount n G C A w) ≤
      ((t+1:ℕ):ℝ) * (1 - ∑ B ∈ G, event B (C B) w) := by
  rw [sum_amount]
  rcases (active n G C w).eq_empty_or_nonempty with he|⟨A,ha⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (h.pointwise w))
  obtain ⟨ha,x,hx,y,hy,hm⟩ := mem_filter.mp ha
  have hh (B) (hb : B ∈ G) : event B (C B) w = 0 := by
    simp [event,hm.none h ha hx hy hb]
  rw [sum_eq_zero hh,sub_zero,mul_one]
  exact_mod_cast active_bound h n w

theorem row_charge (h : Rows G C t D) (ha : A ∈ G)
    (hf : Sample (span G C) (stops t*D) F) :
    (defect G C A:ℝ) * oneOrder (t+1) (stops t*D) ≤
      2 * F (amount (span G C).card G C A) := by
  have hs : core G ⊆ span G C := by
    intro i hi
    obtain ⟨B,hb,hx⟩ := mem_core.mp hi
    exact in_span hb (mem_union_left _ hx)
  let n := (span G C).card
  unfold amount defect
  rw [Nat.cast_sum,sum_mul,hf.sum A (fun x w => ∑ y ∈ holes G C A x,
    bit (Mark n G C A x y w)),mul_sum]
  apply sum_le_sum
  intro x hx
  rw [hf.sum _ (fun y w => bit (Mark n G C A x y w)),mul_sum]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have hy' := (mem_holes.mp hy).1
  have ha' : y ∉ A := disjoint_right.mp (h.disj _ ha) hy'
  have hu : insert y A ⊆ span G C :=
    (insert_subset (mem_union_right _ hy') subset_union_left).trans (in_span ha)
  have hc : (insert y A).card = t+1 := by rw [card_insert_of_notMem ha',h.size _ ha]
  have hv : (C A).erase y ⊆ span G C :=
    (erase_subset _ _).trans (subset_union_right.trans (in_span ha))
  have hd : ((C A).erase y).card ≤ D :=
    (card_le_card (erase_subset _ _)).trans (by have := h.budget _ ha; omega)
  have hh : Disjoint (insert y A) ((C A).erase y) :=
    disjoint_insert_left.mpr ⟨notMem_erase _ _,(h.disj _ ha).mono_right (erase_subset _ _)⟩
  exact controlled hf h hs hu hc hv hd hh (priority x y)

theorem deficit (h : Rows G C t D) :
    (misses G C:ℝ) * oneOrder (t+1) (stops t*D) ≤
      2 * ((t+1:ℕ):ℝ) * (1 - ∑ B ∈ G, weight t (C B).card) := by
  obtain ⟨F,hf⟩ := sample (span G C) (stops t*D)
  let n := (span G C).card
  have hl := sum_le_sum (fun A ha => row_charge h ha hf)
  rw [← sum_mul,← Nat.cast_sum,← mul_sum,
    ← hf.sum G (fun A => amount n G C A)] at hl
  have hu := hf.mono _ _ (budget h n)
  have he (B) (hb : B ∈ G) : F (event B (C B)) = weight t (C B).card := by
    rw [hf.blocks _ (subset_union_left.trans (in_span hb))
      _ (subset_union_right.trans (in_span hb)) (h.disj _ hb),h.size _ hb]
  rw [scale hf.toAverage,hf.sub,hf.const,hf.sum G (fun B => event B (C B)),
    sum_congr rfl he] at hu
  rw [mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

end

end Mettapedia.Combinatorics.WitnessRigidity.PairGround
