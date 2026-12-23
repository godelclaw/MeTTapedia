import Mettapedia.Combinatorics.PolymerGas.CoverProjection
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# From a rooted interaction norm to incidence estimates

A connected cover of size k places a designated anchor within 2rk of
any hit. The number of possible anchors therefore costs a polynomial
in k, even if a box overlaps itself through the periodic boundary.
We pay for the polynomial with a quarter of the input exponent.
-/

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Combinatorics.PolymerGas.CoverBox

variable {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)] {r : ℕ}

/-- Two points in a set covered by k connected boxes of radius r
are at distance at most 2rk in the periodic maximum metric. -/
theorem diameter (hr : 0 < r) {S : Finset (Torus n)}
    {x y : Torus n} (hx : x ∈ S) (hy : y ∈ S) :
    y ∈ box (2*r*coverSize (box r) S) x := by
  obtain ⟨U,hu,hs,he⟩ := (covers hr).attained S
  obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp (hs hx)
  obtain ⟨b,hb,hyb⟩ := mem_biUnion.mp (hs hy)
  have hw {u v : U} (p : ((plaquetteGraph (box r)).induce (U : Set (Torus n))).Walk u v) :
      v.val ∈ box (2*r*p.length) u.val := by
    induction p with
    | nil => exact center _ _
    | @cons u v w h p ih =>
      have hh : (plaquetteGraph (box r)).Adj u.val v.val := h
      obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hh.2
      rw [SimpleGraph.Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm, two_mul]
      exact add (add hz (symm hz')) (by rw [← two_mul]; exact ih)
  apply ((mem_filter.mp hu).2.preconnected ⟨a,ha⟩ ⟨b,hb⟩).elim_path
  intro p
  have hl : p.val.length < U.card := by
    exact p.isPath.length_lt.trans_eq (show Fintype.card (U : Set (Torus n)) = U.card from
      Fintype.card_coe U)
  apply mono _ x (add (add (symm hxa) (hw p.val)) hyb)
  rw [← he]
  exact (show r + 2*r*p.val.length + r = 2*r*(p.val.length+1) by ring).trans_le
    (Nat.mul_le_mul_left _ hl)

/-- Summable price for the possible positions of the anchor. -/
def shellCost (d : ℕ) : ℝ := ∑' k : ℕ, (k:ℝ)^d * Real.exp (-(1/4))^k

theorem shellCost_nonneg (d : ℕ) : 0 ≤ shellCost d :=
  tsum_nonneg fun _ => by positivity

variable {I : Type*} {R C : ℝ}

/-- The hit bound allows an additional growth of half an exponent
from the chart and leaves a quarter exponent for further projection. -/
theorem anchored_hit (hr : 0 < r) (L : Finset I) (root : I → Torus n)
    (X : I → Finset (Torus n)) (hx : ∀ i ∈ L, root i ∈ X i)
    (c P : I → ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hin : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, Real.exp (coverSize (box r) (X i)) * c i ≤ R)
    (hp : ∀ i ∈ L, P i ≤ C * Real.exp ((coverSize (box r) (X i):ℝ)/2) * c i)
    (y : Torus n) :
    ∑ i ∈ L with y ∈ X i, weight r (1/4) (X i) * P i ≤
      (5*(r:ℝ))^d * shellCost d * C * R := by
  let J := L.filter fun i => y ∈ X i
  let f := fun i => coverSize (box r) (X i)
  have he : ‖Real.exp (-(1/4))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    norm_num
  have ha := (summable_pow_mul_geometric_of_norm_lt_one d he).sum_le_tsum (J.image f)
    (fun _ _ => by positivity)
  have hm (i) (hi : i ∈ J) := mem_image_of_mem f hi
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (show 0 ≤ (5*(r:ℝ))^d by positivity)) hC) hR)
  rw [mul_sum, sum_mul, sum_mul]
  apply sum_le_sum
  intro k hk
  let B := box (2*r*k) y
  have hk' : 0 < k := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have h := (card_pos.mpr (show (X i).Nonempty from ⟨_,(mem_filter.mp hi).2⟩)).trans_le
      (volume hr (X i))
    exact Nat.pos_of_mul_pos_right h
  have hc : (B.card:ℝ) ≤ (5*(r:ℝ))^d * (k:ℝ)^d := by
    have h : 2*(2*r*k)+1 ≤ 5*r*k := by nlinarith [Nat.mul_pos hr hk']
    rw [← mul_pow]
    exact_mod_cast (card _ _).trans (Nat.pow_le_pow_left h d)
  let A := J.filter (fun i => f i = k)
  have hs (i) (hi : i ∈ A) : root i ∈ B := by
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    rw [show B = box (2*r*f i) y by rw [hi']]
    exact diameter hr (mem_filter.mp hi).2 (hx i (mem_filter.mp hi).1)
  have hv : ∑ i ∈ A, Real.exp (f i) * c i ≤ (5*(r:ℝ))^d * (k:ℝ)^d * R := by
    rw [← sum_fiberwise_of_maps_to hs]
    exact (sum_le_sum (fun z _ => hin z _ fun _ hi => (mem_filter.mp hi).2)).trans
      (by simpa using mul_le_mul_of_nonneg_right hc hR)
  apply le_trans (b := (Real.exp (-(1/4))^k * C) * ∑ i ∈ A, Real.exp (f i) * c i)
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    refine (mul_le_mul_of_nonneg_left (hp i (mem_filter.mp (mem_filter.mp hi).1).1)
      (Real.exp_pos _).le).trans_eq ?_
    have heq : f i = k := (mem_filter.mp hi).2
    change Real.exp (1/4 * f i) * (C * Real.exp ((f i:ℝ)/2) * c i) =
      Real.exp (-(1/4))^k * C * (Real.exp (f i) * c i)
    rw [← heq, ← Real.exp_nat_mul]
    have hn : Real.exp (1/4 * f i) * Real.exp ((f i:ℝ)/2) =
        Real.exp ((f i:ℝ) * -(1/4)) * Real.exp (f i) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination C * c i * hn
  · exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)


/-- Cost of the incidence test for the nonlinear terms. -/
def anchorCost (d b r u j : ℕ) (a C : ℝ) : ℝ :=
  conversion d b u j a * ((5*(r:ℝ))^d * shellCost d * C)

theorem anchorCost_nonneg (d b r u j : ℕ) (a : ℝ) (hC : 0 ≤ C) :
    0 ≤ anchorCost d b r u j a C := by
  have := shellCost_nonneg d
  unfold anchorCost conversion overhead
  positivity

variable {b t u j : ℕ} [NeZero b] {a : ℝ}

/-- The reserve per coarse site is the reciprocal of the volume
bound on one coarse box. -/
def siteReserve (d t : ℕ) : ℝ := (((2*t+1)^d : ℕ) : ℝ)⁻¹

theorem siteReserve_pos (d t : ℕ) : 0 < siteReserve d t := by
  unfold siteReserve
  positivity

/-- Conversion from the rooted norm on a fine torus to the local
smallness criterion after rescaling and enlarging each read. -/
theorem anchored_project (o : Fine b n) (hr : 0 < r) (ht : 0 < t)
    (hu : 3*r+u ≤ 2^j*t) (ha : 0 ≤ a) (hb : 8*(a+2)*((2:ℝ)^d)^j ≤ b)
    (L : Finset I) (root : I → Fine b n) (X : I → Finset (Fine b n))
    (hx : ∀ i ∈ L, root i ∈ X i) (c P : I → ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hin : ∀ z J, (∀ i ∈ J, root i = z) →
      ∑ i ∈ J, Real.exp (coverSize (box r) (X i)) * c i ≤ R)
    (hp : ∀ i ∈ L, 0 ≤ P i)
    (hm : ∀ i ∈ L, P i ≤ C * Real.exp ((coverSize (box r) (X i):ℝ)/2) * c i)
    (y : Torus n) :
    ∑ i ∈ L with y ∈ project o u (X i),
      weight t a (project o u (X i)) * P i *
        Real.exp ((project o u (X i)).card * siteReserve d t) ≤
      anchorCost d b r u j a C * R := by
  have he : (((2*t+1)^d : ℕ):ℝ) * siteReserve d t ≤ 2 := by
    rw [siteReserve, mul_inv_cancel₀ (by positivity)]
    norm_num
  have hb' : 2 * (a + 2) * (((2^d)^j : ℕ) : ℝ) ≤ b * (1/4) := by
    push_cast
    linarith
  have h := shellCost_nonneg d
  rw [anchorCost, mul_assoc (conversion ..)]
  exact project_hit o L X hr ht hu ha hb' (siteReserve_pos d t).le he hp (by positivity)
    (anchored_hit hr L root X hx c P hR hC hin hm) y

end Mettapedia.Combinatorics.PolymerGas.CoverBox
