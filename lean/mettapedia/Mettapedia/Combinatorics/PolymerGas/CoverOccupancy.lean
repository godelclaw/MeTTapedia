import Mettapedia.Combinatorics.PolymerGas.BoundaryExcursions

/-!
# Exponential moments of occupied components

An upper bound for the mass of simultaneous vertex occupations controls
exponential weights on any selection of disjoint occupied sets.
In particular one can select connected components.
The occupation law may be correlated. In a layer calculation one can pay
the area of the bounding boxes using the square of each component size.
-/

noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.Occupancy

open Finset Real
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {m : Finset V → ℝ} {v : ℝ}

/-- The total weight of configurations containing U. -/
def mass (m : Finset V → ℝ) (U : Finset V) : ℝ :=
  ∑ X, if U ⊆ X then m X else 0

variable (select : Finset V → Finset (Finset V))
    (hdis : ∀ X, (select X : Set (Finset V)).PairwiseDisjoint id)
    (hocc : ∀ X, (select X).biUnion id ⊆ X)

include hdis hocc in
theorem selection_mass (hm : ∀ X, 0 ≤ m X) (hv : 0 ≤ v)
    (h : ∀ U, mass m U ≤ v^U.card) (I : Finset (Finset V)) :
    (∑ X, if I ⊆ select X then m X else 0) ≤ ∏ S ∈ I, v^S.card := by
  by_cases ho : ∃ X, I ⊆ select X
  · obtain ⟨X,hX⟩ := ho
    have hu : v^(I.biUnion id).card = ∏ S ∈ I, v^S.card := by
      have hd := hdis X
      simpa only [id_eq, prod_const] using
        (Finset.prod_biUnion (s := I) (t := id) (f := fun _ => v) (fun _ hS _ hT => hd (hX hS) (hX hT)))
    rw [← hu]
    refine le_trans ?_ (h _)
    apply sum_le_sum
    intro Y _
    split
    next hi =>
      have hy : I.biUnion id ⊆ Y := by
        exact Subset.trans (biUnion_subset_biUnion_of_subset_left (t := id) hi) (hocc Y)
      rw [ite_eq_left hy]
    next => split <;> simp [hm]
  · push Not at ho
    simpa [ho] using (prod_nonneg (s := I) (f := fun S => v^S.card)
      (fun S _ => pow_nonneg hv _))

include hdis hocc in
/-- No independence or control of components outside J is needed. -/
theorem selection_moment (hm : ∀ X, 0 ≤ m X) (hv : 0 ≤ v)
    (h : ∀ U, mass m U ≤ v^U.card) (J : Finset (Finset V)) {f : Finset V → ℝ}
    (hf : ∀ S ∈ J, 0 ≤ f S) :
    (∑ X, m X * exp (∑ S ∈ J ∩ select X, f S)) ≤
      exp (∑ S ∈ J, (exp (f S) - 1) * v^S.card) := by
  let w (S : Finset V) := exp (f S) - 1
  have hw (S) (hS : S ∈ J) : 0 ≤ w S :=
    sub_nonneg.mpr (one_le_exp (hf _ hS))
  have hex (X : Finset V) :
      exp (∑ S ∈ J ∩ select X, f S) =
      ∑ I ∈ J.powerset, if I ⊆ select X then ∏ S ∈ I, w S else 0 := by
    have he : J.powerset.filter (fun I => I ⊆ select X) =
        (J ∩ select X).powerset := by
      ext I
      simp only [mem_filter, mem_powerset, subset_inter_iff]
    rw [← sum_filter, he, ← prod_one_add, exp_sum]
    apply prod_congr rfl
    intro S _
    unfold w
    ring
  simp_rw [hex, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∏ S ∈ J, (1 + w S * v^S.card) := by
      rw [prod_one_add]
      refine sum_le_sum fun I hI => ?_
      rw [prod_mul_distrib]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (selection_mass select hdis hocc hm hv h I)
        (prod_nonneg fun S hS => hw S ((mem_powerset.mp hI) hS)))
      rw [mul_sum]
      apply sum_le_sum
      intro X _
      split <;> simp [mul_comm]
    _ ≤ _ := by
      rw [exp_sum]
      apply prod_le_prod₀
      · exact fun S hS => add_nonneg zero_le_one (mul_nonneg (hw S hS) (pow_nonneg hv _))
      · intro S _
        rw [add_comm]
        exact add_one_le_exp _

theorem components (hm : ∀ X, 0 ≤ m X) (hv : 0 ≤ v)
    (h : ∀ U, mass m U ≤ v^U.card) (I : Finset (Finset V)) :
    (∑ X, if I ⊆ componentFamily G X then m X else 0) ≤ ∏ S ∈ I, v^S.card :=
  selection_mass (componentFamily G)
    (fun X => (isComponentFamily_componentFamily G X).2.1)
    (fun X => (biUnion_componentFamily G X).subset) hm hv h I

/-- No independence or control of components outside J is needed. -/
theorem moment (hm : ∀ X, 0 ≤ m X) (hv : 0 ≤ v)
    (h : ∀ U, mass m U ≤ v^U.card) (J : Finset (Finset V)) {f : Finset V → ℝ}
    (hf : ∀ S ∈ J, 0 ≤ f S) :
    (∑ X, m X * exp (∑ S ∈ J ∩ componentFamily G X, f S)) ≤
      exp (∑ S ∈ J, (exp (f S) - 1) * v^S.card) :=
  selection_moment (componentFamily G)
    (fun X => (isComponentFamily_componentFamily G X).2.1)
    (fun X => (biUnion_componentFamily G X).subset) hm hv h J hf

theorem tail (hm : ∀ X, 0 ≤ m X) (hv : 0 ≤ v)
    (h : ∀ U, mass m U ≤ v^U.card) (J : Finset (Finset V)) {f : Finset V → ℝ}
    (hf : ∀ S ∈ J, 0 ≤ f S) (t : ℝ) :
    (∑ X, if t ≤ ∑ S ∈ J ∩ componentFamily G X, f S then m X else 0) ≤
      exp ((∑ S ∈ J, (exp (f S) - 1) * v^S.card) - t) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _), sum_mul]
  refine le_trans (sum_le_sum fun X _ => ?_) (moment G hm hv h J hf)
  split
  next ht => exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) (hm _)
  next => rw [zero_mul]; exact mul_nonneg (hm _) (exp_pos _).le

/-- A layer of side L incurs an exponential loss in L when the sum of
squared sizes exceeds a fixed fraction of L². The hypothesis on J counts
all candidates, including those outside the layer with a box meeting it. -/
theorem area (hm : ∀ X, 0 ≤ m X) (hv : 0 ≤ v)
    (h : ∀ U, mass m U ≤ v^U.card) (J : Finset (Finset V))
    {L ε : ℝ} (hL : 0 < L) (hs : ∀ S ∈ J, (S.card : ℝ) ≤ L)
    (hcost : ∑ S ∈ J, (S.card : ℝ)^2 * (exp 1 * v)^S.card ≤ ε * L^2) :
    (∑ X, if 2*ε*L^2 ≤ ∑ S ∈ J ∩ componentFamily G X, (S.card : ℝ)^2
            then m X else 0) ≤ exp (-ε*L) := by
  let f (S : Finset V) := (S.card : ℝ)^2 / L
  have hf (S) (_ : S ∈ J) : 0 ≤ f S := by unfold f; positivity
  have hsum : ∑ S ∈ J, (exp (f S) - 1) * v^S.card ≤ ε * L := by
    refine le_trans ?_ (b := (∑ S ∈ J, (S.card : ℝ)^2 * (exp 1 * v)^S.card) / L)
      ((div_le_iff₀ hL).mpr (by nlinarith))
    rw [Finset.sum_div]
    refine sum_le_sum fun S hS => ?_
    have he : exp (f S) - 1 ≤ f S * exp (f S) := by
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-(f S))) (exp_pos (f S)).le
      rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at hh
      linarith
    have hc : f S ≤ ↑S.card :=
      (div_le_iff₀ hL).mpr (by nlinarith [hs _ hS])
    calc
      _ ≤ f S * exp (↑S.card) * v^S.card :=
        mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hc)
          (hf S hS))) (pow_nonneg hv _)
      _ = _ := by
        rw [mul_pow, ← exp_nat_mul, mul_one]
        unfold f
        ring
  have ht := tail G hm hv h J hf (2*ε*L)
  refine le_trans ?_ (ht.trans (exp_le_exp.mpr (show _ ≤ -ε*L by linarith)))
  apply sum_le_sum
  intro X _
  simp only [f, ← Finset.sum_div, le_div_iff₀ hL, sq, ← mul_assoc, le_refl]

private theorem truncated_geom {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (n : ℕ) :
    (∑ j ∈ range n, if j = 0 then 0 else x^j) ≤ 2*x := by
  have ht (k : ℕ) : ∑ j ∈ range k, x^j ≤ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ', pow_zero]
      simp_rw [pow_succ', ← mul_sum]
      nlinarith
  cases n with
  | zero => simp [hx]
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, pow_succ', ← mul_sum]
    nlinarith [ht n]

/-- At each size j choose roots in a layer thickened by j in two transverse
directions. The graph need only have a bounded degree. -/
theorem catalogue (J : Finset (Finset V)) (roots : ℕ → Finset V)
    {Δ : ℕ} (hΔ : ∀ i, G.degree i ≤ Δ)
    (hJ : ∀ S ∈ J, ∃ i ∈ roots S.card, i ∈ S ∧ (G.induce (S : Set V)).Connected)
    {B : ℝ} (hB : 0 ≤ B)
    (hR : ∀ j, ((roots j).card : ℝ) ≤ B*(↑j+1)^2) (hv : 0 ≤ v)
    (hsmall : 16 * (↑Δ + 1 : ℝ)^2 * (exp 1 * v) ≤ 1/2) :
    (∑ S ∈ J, (S.card : ℝ)^2 * (exp 1 * v)^S.card) ≤
      B * (2 * (16 * (↑Δ + 1 : ℝ)^2 * (exp 1 * v))) := by
  let q := 16 * (↑Δ + 1 : ℝ)^2 * (exp 1 * v)
  have hc (j : ℕ) : (J.filter fun S => S.card = j).card ≤
      (roots j).card * (Δ+1)^(2*j) := by
    have hu : (J.filter fun S => S.card = j) ⊆
        (roots j).biUnion (fun i => rootedConnectedSets G i j) := by
      intro S h
      obtain ⟨hS,rfl⟩ := mem_filter.mp h
      obtain ⟨i,hi,hiS,hcon⟩ := hJ S hS
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hiS,rfl,hcon⟩⟩
    refine le_trans (card_le_card hu) (card_biUnion_le.trans ?_)
    simpa only [sum_const, smul_eq_mul] using
      sum_le_sum (s := roots j) fun i _ => card_rootedConnectedSets_le G hΔ i j
  have hu (S) (_ : S ∈ J) : S.card ∈ range (Fintype.card V + 1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (card_le_univ _))
  rw [← sum_fiberwise_of_maps_to' (g := fun S : Finset V => S.card) hu
    (fun j => (j : ℝ)^2 * (exp 1 * v)^j)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (truncated_geom (by unfold q; positivity : 0 ≤ q) hsmall (Fintype.card V+1)) hB)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [sum_const, nsmul_eq_mul]
  split
  next hj => simp [hj]
  next =>
    have ht : ((J.filter fun S => S.card = j).card : ℝ) ≤
        B * (↑j+1)^2 * (↑Δ+1)^ (2*j) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hR j)
        (pow_nonneg (by positivity : 0 ≤ (↑Δ+1:ℝ)) (2*j)))
      exact_mod_cast hc j
    have hj : (↑j : ℝ) + 1 ≤ 2^j := by
      exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
    calc
      _ ≤ B * (2^j)^2 * (↑Δ+1)^(2*j) * ((2^j)^2 * (exp 1 * v)^j) := by
        have h₁ : (↑j : ℝ) ≤ 2^j := by linarith
        refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
        gcongr
      _ = _ := by
        unfold q
        have ht' : (16 : ℝ)^j = (2^j)^4 := by
          rw [show (16:ℝ) = 2^4 by norm_num, ← pow_mul, mul_comm 4 j, pow_mul]
        rw [pow_mul (↑Δ+1:ℝ) 2 j]
        simp only [mul_pow, ht']
        ring

end Mettapedia.Combinatorics.PolymerGas.Occupancy
