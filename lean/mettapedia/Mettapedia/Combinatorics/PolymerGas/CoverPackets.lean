import Mettapedia.Combinatorics.PolymerGas.CoverEstimate
import Mettapedia.Combinatorics.PolymerGas.CoverNonlinear
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Connected packets of overlapping exponential interactions

Apply the connected set estimate once to form joint moments of
overlapping factors and a second time to take their gas logarithm.
The resulting bound subtracts the original linear interaction exactly
once. Both estimates use the same site budget.
-/

noncomputable section
set_option autoImplicit false

open Finset Mettapedia.Analysis
open scoped Classical

namespace Mettapedia.Combinatorics.PolymerGas

open SubsetExpansion

variable {V X : Type*} [Fintype V] [DecidableEq V] (supp : V → Finset X)

namespace Packet

abbrev Label := ↥(connectedPlaquettes supp)

def reads (p : Label supp) := plaquetteSupport supp p.1

def total (a : V → ℝ) (p : Label supp) := ∑ i ∈ p.val, a i

def linear (m : V → ℝ) (p : Label supp) :=
  if p.val.card = 1 then total supp m p else 0

def budget (m : V → ℝ) (p : Label supp) :=
  ∏ i ∈ p.val, (Real.exp (m i) - 1)

theorem nonempty (hne : ∀ i, (supp i).Nonempty) (p : Label supp) :
    (reads supp p).Nonempty := by
  obtain ⟨i⟩ := ((mem_filter.mp p.2).2).nonempty
  obtain ⟨x,hx⟩ := hne i.val
  exact ⟨x, mem_biUnion.mpr ⟨i.val,i.property,hx⟩⟩

theorem total_ge {δ : ℝ} {a : V → ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) (p : Label supp) :
    (reads supp p).card * δ ≤ total supp a p := by
  refine le_trans ?_ (sum_le_sum (s := p.val) (fun i _ => hsize i))
  rw [← sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_biUnion_le) hδ

theorem budget_nonneg {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) (p : Label supp) :
    0 ≤ budget supp m p :=
  prod_nonneg fun i _ => sub_nonneg.mpr (Real.one_le_exp (hm i))

theorem linear_le {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) (p : Label supp) :
    linear supp m p ≤ budget supp m p := by
  unfold linear
  split_ifs with h
  · obtain ⟨i,hi⟩ := card_eq_one.mp h
    simp only [total, budget, hi, sum_singleton, prod_singleton]
    linarith [Real.add_one_le_exp (m i)]
  exact budget_nonneg supp hm p

variable (W : Finset X → ℝ) (hw : ∀ S, 1 ≤ W S)
  (hu : ∀ S T, ¬Disjoint S T → W (S ∪ T) ≤ W S * W T)

def weight : UnionWeight (Label supp) := footprintWeight W (reads supp) hw 0 le_rfl

theorem weight_single (p : Label supp) : weight supp W hw {p} = W (reads supp p) := by
  simp [weight, footprintWeight, supportCardinalityCostWeight, Real.exp_log
    (zero_lt_one.trans_le (hw _))]

def single (i : V) : Label supp := ⟨{i}, by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [coe_singleton]
  exact SimpleGraph.Connected.of_subsingleton⟩

@[simp] theorem reads_single (i : V) : reads supp (single supp i) = supp i := by
  simp [reads, single, plaquetteSupport]

@[simp] theorem linear_single (m : V → ℝ) (i : V) : linear supp m (single supp i) = m i := by
  simp [linear, total, single]

include hw hu in
private theorem root {m a : V → ℝ}
    (hm : ∀ i, 0 ≤ m i)
    (h : ∀ i, ∑ j ∈ (plaquetteGraph supp).neighborFinset i,
      (W (supp j) * (Real.exp (m j) - 1) * Real.exp (a j)) * Real.exp (a j) ≤ a i)
    (i : V) :
    ∑ p : Label supp with i ∈ p.val,
      W (reads supp p) * budget supp m p * Real.exp (total supp a p) ≤
      W (supp i) * (Real.exp (m i) - 1) * Real.exp (a i) * Real.exp (a i) := by
  let w (j) := W (supp j) * (Real.exp (m j) - 1) * Real.exp (a j)
  have hn (j) : 0 ≤ w j := mul_nonneg (mul_nonneg (zero_le_one.trans (hw _))
    (sub_nonneg.mpr (Real.one_le_exp (hm j)))) (Real.exp_pos _).le
  apply le_trans _ (connectedWeight_le_of_neighbor_sum (plaquetteGraph supp) hn h univ i)
  apply le_trans (b := ∑ p : Label supp with i ∈ p.val, ∏ j ∈ p.val, w j)
  · apply sum_le_sum
    intro p _
    unfold total w
    rw [Real.exp_sum, prod_mul_distrib, prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_right (connected_footprint_le W supp hw hu _ p.2)
      (budget_nonneg supp hm p)
  · unfold connectedWeight
    refine le_of_eq (sum_bij (fun p _ => p.val) ?_ ?_ ?_ ?_)
    · exact fun p hp => (mem_rootedFamily _).mpr
        ⟨subset_univ _, (mem_filter.mp hp).2, (mem_filter.mp p.2).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro S hS
      have hh := (mem_rootedFamily _).mp hS
      exact ⟨⟨S, mem_filter.mpr ⟨mem_univ _, hh.2.2⟩⟩,
        mem_filter.mpr ⟨mem_univ _,hh.2.1⟩,rfl⟩
    · exact fun _ _ => rfl


include hw hu in
private theorem site {m a : V → ℝ} {δ : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hit : ∀ z, ∑ i : V with z ∈ supp i,
      W (supp i) * (Real.exp (m i) - 1) * Real.exp (a i) * Real.exp (a i) ≤ δ)
    (hsize : ∀ i, (supp i).card * δ ≤ a i) (z : X) :
    ∑ p : Label supp with z ∈ reads supp p,
      weight supp W hw {p} * budget supp m p * Real.exp (total supp a p) ≤
    ∑ i : V with z ∈ supp i,
      W (supp i) * (Real.exp (m i) - 1) * Real.exp (a i) * Real.exp (a i) := by
  let w (j) := W (supp j) * (Real.exp (m j) - 1) * Real.exp (a j)
  have hn (j) : 0 ≤ w j := mul_nonneg (mul_nonneg (zero_le_one.trans (hw _))
    (sub_nonneg.mpr (Real.one_le_exp (hm j)))) (Real.exp_pos _).le
  have hh (p) := mul_nonneg (mul_nonneg (zero_le_one.trans (hw (reads supp p)))
    (budget_nonneg supp hm p)) (Real.exp_pos (total supp a p)).le
  simp_rw [weight_single]
  apply (sum_le_of_hits _ (univ.filter (fun i => z ∈ supp i)) (fun p i => i ∈ p.val)
    (fun p _ => hh p) ?_).trans
  · apply sum_le_sum
    intro i _
    apply le_trans _ (root supp W hw hu hm (neighbor_le_of_hits supp hn hit hsize) i)
    exact sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩) (fun p _ _ => hh p)
  · intro p hp
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (mem_filter.mp hp).2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,hi⟩

theorem sum_linear (m : V → ℝ) (z : X) :
    ∑ p : Label supp with z ∈ reads supp p, weight supp W hw {p} * linear supp m p =
      ∑ i : V with z ∈ supp i, W (supp i) * m i := by
  have hi : Function.Injective (single supp) := by
    intro i j h
    simpa [single] using congrArg Subtype.val h
  symm
  apply Eq.trans (b := ∑ p ∈ (univ.filter (fun i => z ∈ supp i)).image (single supp),
    weight supp W hw {p} * linear supp m p)
  · rw [sum_image hi.injOn]
    simp [weight_single]
  · apply sum_subset
    · intro p hp
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hp
      simp [show z ∈ supp i from (mem_filter.mp hi').2]
    · intro p hp hs
      have hc : p.val.card ≠ 1 := by
        intro h
        obtain ⟨i,hi'⟩ := card_eq_one.mp h
        have he : single supp i = p := Subtype.ext hi'.symm
        exact hs (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, by
          simpa [← he] using (mem_filter.mp hp).2⟩, he⟩)
      simp [linear,hc]

private theorem exp_mono_scaled {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    Real.exp (t*x) - 1 ≤ t * Real.exp x := by
  have hu := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) ht (sub_nonneg.mpr ht')
    (by ring : t + (1-t) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hu
  linarith


def allowance (δ : ℝ) (i : V) := δ * (supp i).card

private theorem two_reserves {d σ δ m : ℝ} (hd : 1 ≤ d) (hs : 0 < σ)
    (hδ : 0 ≤ δ) (hsmall : 3 * δ ≤ σ) (hm : 0 ≤ m) (hm' : m ≤ δ) :
    let P := (Real.exp m - 1) * Real.exp (δ * d) * Real.exp (δ * d)
    P ≤ m * Real.exp (σ * d) ∧
    P - m ≤ (3 * δ / σ) * (m * Real.exp (σ * d)) := by
  intro P
  have he : Real.exp m - 1 ≤ m * Real.exp m := by
    have hu := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-m)) (Real.exp_pos m).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hu
    linarith
  have hP : P ≤ m * Real.exp (3 * δ * d) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le) (Real.exp_pos _).le)
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hm
    exact Real.exp_le_exp.mpr (by nlinarith)
  refine ⟨hP.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hd))) hm), ?_⟩
  have ht := exp_mono_scaled (show 0 ≤ 3 * δ / σ by positivity) ((div_le_one hs).mpr hsmall)
    (σ * d)
  rw [← mul_assoc, div_mul_cancel₀ _ hs.ne'] at ht
  linarith [mul_le_mul_of_nonneg_left ht hm]

/-- Comparison for the nonlinear part, before evaluating any fields. -/
def remainder (m : V → ℝ) (S : Finset (Label supp)) :=
  |regularLog (reads supp) (-(budget supp m)) S| - singletonPart (linear supp m) S

include hw hu in
/-- Site cost of the full nonlinear remainder. The reserve σ is
charged only on the original elementary supports. -/
theorem nonlinear_hit {σ δ : ℝ} {m : V → ℝ} (hne : ∀ i, (supp i).Nonempty)
    (hs : 0 < σ) (hδ : 0 ≤ δ) (hsmall : 3 * δ ≤ σ) (hm : ∀ i, 0 ≤ m i)
    (hit : ∀ z, ∑ i : V with z ∈ supp i,
      W (supp i) * m i * Real.exp (σ * (supp i).card) ≤ δ) :
    KoteckyPreissCondition (plaquetteGraph (reads supp))
      (fun p => ((-budget supp m p : ℝ) : ℂ)) (total supp (allowance supp δ)) ∧
    (∀ S, 0 ≤ remainder supp m S) ∧
    ∀ z, ∑ S ∈ connectedPlaquettes (reads supp) with z ∈ plaquetteSupport (reads supp) S,
      W (plaquetteSupport (reads supp) S) * remainder supp m S ≤ 3 * δ / σ * δ := by
  have hn (i) := zero_le_one.trans (hw (supp i))
  have hm' (i) : m i ≤ δ := by
    obtain ⟨z,hz⟩ := hne i
    apply le_trans _ (hit z)
    refine le_trans ?_ (single_le_sum
      (f := fun j => W (supp j) * m j * Real.exp (σ * (supp j).card))
      (fun j _ => mul_nonneg (mul_nonneg (hn _) (hm j)) (Real.exp_pos _).le)
      (mem_filter.mpr ⟨mem_univ _,hz⟩))
    exact (le_mul_of_one_le_left (hm i) (hw _)).trans
      (le_mul_of_one_le_right (mul_nonneg (hn _) (hm i)) (Real.one_le_exp (by positivity)))
  let a := allowance supp δ
  have hsize (i) : (supp i).card * δ ≤ a i := (mul_comm _ _).le
  have hx (i) := two_reserves (show 1 ≤ ((supp i).card : ℝ) by
    exact_mod_cast (Finset.card_pos.mpr (hne i))) hs hδ hsmall (hm i) (hm' i)
  let e (i) := W (supp i) * (Real.exp (m i) - 1) * Real.exp (a i) * Real.exp (a i)
  have he (z) : ∑ i : V with z ∈ supp i, e i ≤ δ := by
    apply le_trans _ (hit z)
    apply sum_le_sum
    intro i _
    unfold e
    simpa only [mul_assoc, a, allowance] using mul_le_mul_of_nonneg_left (hx i).1 (hn i)
  have hb (z) := site supp W hw hu hm he hsize z
  have hhit (z) := (hb z).trans (he z)
  have hc := total_ge supp hδ hsize
  have hkp := kp_of_weighted_hits _ _ (nonempty supp hne) (budget_nonneg supp hm) hδ hhit hc
  obtain ⟨hq,hq'⟩ := subtracted_log_hit _ _ (nonempty supp hne) (budget_nonneg supp hm)
    (linear_le supp hm) hδ hhit hc
  refine ⟨hkp,hq,fun z => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hit z) (by positivity : 0 ≤ 3 * δ / σ))
  apply le_trans _ ((hq' z).trans ?_)
  · apply sum_le_sum
    intro S hS
    apply mul_le_mul_of_nonneg_right _ (hq S)
    have hc' := connected_footprint_le W (reads supp) hw hu S (mem_filter.mp hS).1
    simp only [weight, footprintWeight, supportCardinalityCostWeight, zero_mul, zero_add,
      Real.exp_sum, Real.exp_log (zero_lt_one.trans_le (hw _))]
    exact hc'
  · simp_rw [mul_sub, ← mul_assoc, sum_sub_distrib]
    rw [sum_linear, mul_sum]
    refine le_trans (sub_le_sub_right (hb z) _) ?_
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have ht := mul_le_mul_of_nonneg_left (hx i).2 (hn i)
    simp only [a, allowance]
    convert ht using 1 <;> ring

end Packet

end Mettapedia.Combinatorics.PolymerGas
