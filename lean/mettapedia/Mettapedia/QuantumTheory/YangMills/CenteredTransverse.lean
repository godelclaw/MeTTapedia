import Mettapedia.QuantumTheory.YangMills.CenteredTileMoment

/-!
# Exact squared gain of translated straight runs

The path connectors contribute a difference of endpoint potentials
when their law is common to the directions. For the straight part
the squared counting norm is controlled by a collision probability
on the three transverse digits. The axial shift may depend on all
three digits. The test attaining the bound is constant along the axis.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.CenteredTransverse

open CenteredConnectors CenteredTileBound SU2CenteredBlock

def same (i : Axis) (z w : Site) := ∀ j, j ≠ i → z j = w j

variable {k : ℕ} {n : Axis → ℕ} {i : Axis}

def fiber (k : ℕ) (i : Axis) (z : Site) :=
  (tile k).filter (same i z)

/-- The value at an offset is the mass of its entire transverse class. -/
def mass (k : ℕ) (i : Axis) (ν : Choice → ℝ) (z : Site) :=
  ∑ p ∈ paths k, if same i p.1 z then ν p else 0

def collision (k : ℕ) (i : Axis) (ν : Choice → ℝ) :=
  ∑ p ∈ paths k, ν p * mass k i ν p.1

def gain (k : ℕ) (i : Axis) (ν : Choice → ℝ) :=
  (↑(2*k+1 : ℕ) : ℝ) * collision k i ν

def sample (k : ℕ) (i : Axis) (x : Box n) (z : Site) (u : ℕ) :=
  point k n x z + u • unit (dilate k n) i

def transfer (k : ℕ) (i : Axis) (ν : Choice → ℝ)
    (f : Box (dilate k n) → ℝ) (x : Box n) :=
  ∑ p ∈ paths k, ν p * ∑ u ∈ range (2*k+1), f (sample k i x p.1 u)

section
variable [∀ j, NeZero (n j)]

private theorem period (f : Box (dilate k n) → ℝ) (z : Site) (s : ℕ) :
    (∑ x : Box n, f (sample k i x z (s+(2*k+1)))) =
    ∑ x : Box n, f (sample k i x z s) := by
  have he (x : Box n) :
      sample k i x z (s+(2*k+1)) = sample k i (x + unit n i) z s := by
    have h : anchor k n (x + unit n i) =
        anchor k n x + (2*k+1) • unit (dilate k n) i := (rectangle k n).step x i
    unfold sample point
    rw [add_smul,h]
    abel
  simp_rw [he]
  exact Equiv.sum_comp (Equiv.addRight (unit n i)) (fun x => f (sample k i x z s))

private theorem run_period (f : Box (dilate k n) → ℝ) (z : Site) (s : ℕ) :
    (∑ x : Box n, ∑ u ∈ range (2*k+1), f (sample k i x z (s+u))) =
    ∑ x : Box n, ∑ u ∈ range (2*k+1), f (sample k i x z u) := by
  let g (t : ℕ) := ∑ x : Box n, f (sample k i x z t)
  rw [sum_comm, sum_comm (s := (univ : Finset (Box n))) (t := range (2*k+1))
    (f := fun x u => f (sample k i x z u))]
  change (∑ u ∈ range (2*k+1), g (s+u)) = ∑ u ∈ range (2*k+1), g u
  induction s with
  | zero => simp
  | succ s ih =>
    have h := sum_range_sub (fun u => g (s+u)) (2*k+1)
    simp only [← add_assoc,add_zero, sum_sub_distrib] at h
    have he : g (s+(2*k+1)) = g s := period f z s
    rw [← add_assoc] at he
    rw [he,sub_self] at h
    rw [← ih]
    exact (sum_congr rfl fun u _ => congrArg g (add_right_comm s 1 u)).trans (sub_eq_zero.mp h)

private def digit (k : ℕ) (i : Axis) (z : Site) (u : ℕ) : Site :=
  Function.update z i ((u:ℤ)-k)

private theorem fiber_sum (i : Axis) {z : Site} (hz : z ∈ tile k) (f : Site → ℝ) :
    (∑ u ∈ range (2*k+1), f (digit k i z u)) = ∑ t ∈ fiber k i z, f t := by
  apply sum_bij (fun u _ => digit k i z u)
  · intro u hu
    have := mem_range.mp hu
    refine mem_filter.mpr ⟨mem_tile.mpr fun j => ?_, fun j hj => ?_⟩
    · by_cases hj : j = i
      · subst j
        simp only [digit, Function.update_self]
        omega
      · simpa only [digit, Function.update_of_ne hj] using mem_tile.mp hz j
    · simp [digit, hj]
  · intro u _ v _ h
    have he := congrFun h i
    simp only [digit, Function.update_self] at he
    omega
  · intro y hy
    obtain ⟨ht,he⟩ := mem_filter.mp hy
    have := mem_tile.mp ht i
    refine ⟨(y i+k).toNat, mem_range.mpr (by omega), ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp only [digit, Function.update_self]
      omega
    · simpa only [digit, Function.update_of_ne hj] using he j hj
  · intros
    rfl

omit [∀ j, NeZero (n j)] in
private theorem sample_digit (x : Box n) (z : Site) (u : ℕ) :
    sample k i x (digit k i z 0) u = point k n x (digit k i z u) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [sample, point, unit, digit]
    ring
  · simp [sample, point, unit, digit, hj]

/-- Every axial starting point samples the same transverse cylinder
after summing over the output bases. -/
theorem cylinder (i : Axis) {z : Site} (hz : z ∈ tile k) (f : Box (dilate k n) → ℝ) :
    (∑ x : Box n, ∑ u ∈ range (2*k+1), f (sample k i x z u)) =
    ∑ x : Box n, ∑ t ∈ fiber k i z, f (point k n x t) := by
  let s := (z i+k).toNat
  have he : z = digit k i z s := by
    funext j
    by_cases hj : j = i
    · subst j
      have := mem_tile.mp hz i
      simp only [digit, Function.update_self,s]
      omega
    · simp [digit,hj]
  have hs (x : Box n) (u : ℕ) :
      sample k i x z u = sample k i x (digit k i z 0) (s+u) := by
    change point k n x z + _ = point k n x _ + _
    have h := sample_digit (k := k) (i := i) x z s
    rw [← he] at h
    unfold sample at h
    rw [add_smul, ← add_assoc,h]
  simp_rw [hs]
  rw [run_period]
  apply sum_congr rfl
  intro x _
  simp_rw [sample_digit]
  exact fiber_sum i hz (fun t => f (point k n x t))

/-- The fine array of transverse masses. -/
def load (k : ℕ) (i : Axis) (ν : Choice → ℝ) (y : Box (dilate k n)) : ℝ :=
  mass k i ν ((Equiv.ofBijective _ (point_bij (n := n) k)).symm y).2

theorem at_point (ν : Choice → ℝ) (x : Box n) {z : Site} (hz : z ∈ tile k) :
    load k i ν (point k n x z) = mass k i ν z := by
  let e := Equiv.ofBijective _ (point_bij (n := n) k)
  change mass k i ν (e.symm (e (x, ⟨z,hz⟩))).2 = _
  rw [Equiv.symm_apply_apply]

theorem at_sample (ν : Choice → ℝ) (x : Box n) {z : Site} (hz : z ∈ tile k)
    {u : ℕ} (hu : u ∈ range (2*k+1)) :
    load k i ν (sample k i x z u) = mass k i ν z := by
  let f (y : Box (dilate k n)) := (load k i ν y - mass k i ν z)^2
  have hn (y) : 0 ≤ f y := sq_nonneg _
  have he (y : Box n) (w : Site) (hw : w ∈ fiber k i z) : f (point k n y w) = 0 := by
    obtain ⟨ht,hs⟩ := mem_filter.mp hw
    have hm : mass k i ν w = mass k i ν z := by
      unfold mass
      apply sum_congr rfl
      intro p _
      have hiff : same i p.1 w ↔ same i p.1 z := by
        unfold same
        exact ⟨fun h j hj => (h j hj).trans (hs j hj).symm,
          fun h j hj => (h j hj).trans (hs j hj)⟩
      simp only [hiff]
    simp [f,at_point ν y ht,hm]
  have h := cylinder i hz f
  rw [sum_eq_zero (s := univ) (f := fun y => ∑ w ∈ fiber k i z, f (point k n y w))
    (fun y _ => sum_eq_zero (he y))] at h
  have hx := (sum_eq_zero_iff_of_nonneg
    (fun y _ => sum_nonneg fun v _ => hn (sample k i y z v))).mp h x (mem_univ x)
  have hv := (sum_eq_zero_iff_of_nonneg (fun v _ => hn (sample k i x z v))).mp hx u hu
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)

/-- The transpose sends a constant output to the transverse mass. -/
theorem column (ν : Choice → ℝ) (f : Box (dilate k n) → ℝ) :
    (∑ x : Box n, transfer k i ν f x) = ∑ y, load k i ν y * f y := by
  rw [← cells (n := n) k]
  unfold transfer
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine Eq.trans (sum_congr rfl fun p hp =>
    congrArg (ν p * ·) (cylinder i (mem_product.mp hp).1 f)) ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [fiber, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [at_point ν x hz,mass, sum_mul]
  simp only [ite_mul,zero_mul]

theorem row (ν : Choice → ℝ) (x : Box n) :
    transfer k i ν (load k i ν) x = gain k i ν := by
  rw [transfer,gain,collision,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_congr (s₂ := range (2*k+1)) (g := fun _ => mass k i ν p.1) rfl
    (fun u hu => at_sample ν x (mem_product.mp hp).1 hu),sum_const,card_range,nsmul_eq_mul]
  ring

theorem extremizer (ν : Choice → ℝ) :
    (∑ y : Box (dilate k n), load k i ν y ^ 2) =
    (Fintype.card (Box n) : ℝ) * gain k i ν := by
  simp_rw [sq]
  rw [← column]
  simp [row]

theorem mass_nn {ν : Choice → ℝ} (hν : ∀ p ∈ paths k, 0 ≤ ν p) (z : Site) :
    0 ≤ mass k i ν z := by
  exact sum_nonneg fun p hp => ite_nonneg (hν p hp) le_rfl

theorem gain_nn {ν : Choice → ℝ} (hν : ∀ p ∈ paths k, 0 ≤ ν p) :
    0 ≤ gain k i ν :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun p hp =>
    mul_nonneg (hν p hp) (mass_nn hν _))

variable {ν : Choice → ℝ}

theorem mass_ge (hν : ∀ p ∈ paths k, 0 ≤ ν p) {p : Choice} (hp : p ∈ paths k) :
    ν p ≤ mass k i ν p.1 := by
  let f (t : Choice) := if same i t.1 p.1 then ν t else 0
  have hn : ∀ t ∈ paths k, 0 ≤ f t := fun t ht => ite_nonneg (hν t ht) le_rfl
  calc
    _ = f p := (ite_eq_left (show same i p.1 p.1 from fun _ _ => rfl)).symm
    _ ≤ _ := single_le_sum hn hp

theorem gain_pos (hν : ∀ p ∈ paths k, 0 ≤ ν p)
    (ht : ∑ p ∈ paths k, ν p = 1) : 0 < gain k i ν := by
  have he : ∃ p ∈ paths k, 0 < ν p := by
    by_contra! h
    have := sum_nonpos h
    linarith
  obtain ⟨p,hp,h⟩ := he
  refine mul_pos (by positivity) (sum_pos' (fun t ht =>
    mul_nonneg (hν t ht) (mass_nn hν _)) ?_)
  exact ⟨p,hp,mul_pos h (h.trans_le (mass_ge hν hp))⟩

/-- A square identity for the transpose approximation of a fine array by
one coefficient per coarse base. Entries of zero mass are left out here. -/
theorem square (hν : ∀ p ∈ paths k, 0 ≤ ν p)
    (f : Box (dilate k n) → ℝ) (x : Box n) (t : ℝ) :
    transfer k i ν (fun y => (f y - t * load k i ν y)^2 / load k i ν y) x =
    transfer k i ν (fun y => (f y)^2 / load k i ν y) x -
      2 * t * transfer k i ν f x + t^2 * gain k i ν := by
  rw [← row (n := n) (x := x),transfer,transfer,transfer,transfer,mul_sum,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rcases (hν p hp).eq_or_lt with h|h
  · simp [← h]
  rw [mul_left_comm (2*t),mul_left_comm (t^2),← mul_sub,← mul_add]
  congr 1
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have hpos : 0 < load k i ν (sample k i x p.1 u) := by
    rw [at_sample ν x (mem_product.mp hp).1 hu]
    exact h.trans_le (mass_ge hν hp)
  field_simp
  ring

/-- The counting error includes the entire unobserved part of the array. -/
theorem defect (hν : ∀ p ∈ paths k, 0 ≤ ν p)
    (f : Box (dilate k n) → ℝ) (t : Box n → ℝ) :
    (∑ y, f y ^ 2) - 2 * (∑ x, t x * transfer k i ν f x) +
        gain k i ν * (∑ x, t x ^ 2) =
    (∑ y, if load k i ν y = 0 then f y ^ 2 else 0) +
      ∑ x, transfer k i ν (fun y => (f y - t x * load k i ν y)^2 / load k i ν y) x := by
  simp_rw [square hν,mul_assoc (2:ℝ),sum_add_distrib,sum_sub_distrib,
    ← mul_sum, ← sum_mul,column]
  have he : (∑ y, if load k i ν y = 0 then f y ^ 2 else 0) +
      (∑ y, load k i ν y * (f y ^ 2 / load k i ν y)) = ∑ y, f y ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : load k i ν y = 0
    · simp [h]
    · simp [h, mul_div_cancel₀]
  linarith

theorem operator_le (hν : ∀ p ∈ paths k, 0 ≤ ν p)
    (ht : ∑ p ∈ paths k, ν p = 1) (f : Box (dilate k n) → ℝ) :
    (∑ x : Box n, (transfer k i ν f x)^2) ≤ gain k i ν * ∑ y, f y ^ 2 := by
  let g := gain k i ν
  have hg : 0 < g := gain_pos hν ht
  let t (x : Box n) := transfer k i ν f x / g
  have h := defect (i := i) hν f t
  have h0 : 0 ≤ (∑ y, f y ^ 2) - 2 * (∑ x, t x * transfer k i ν f x) +
        g * (∑ x, t x ^ 2) := by
    refine le_trans ?_ h.ge
    refine add_nonneg (sum_nonneg fun y _ => ite_nonneg (sq_nonneg _) le_rfl)
      (sum_nonneg fun x _ => sum_nonneg fun p hp => mul_nonneg (hν p hp)
        (sum_nonneg fun u hu => div_nonneg (sq_nonneg _) ?_))
    rw [at_sample ν x (mem_product.mp hp).1 hu]
    exact mass_nn hν _
  have h1 : g * (∑ x, t x ^ 2) = ∑ x, t x * transfer k i ν f x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp [t]
    field_simp
  have h2 : (∑ x : Box n, (transfer k i ν f x)^2) =
      g * ∑ x, t x * transfer k i ν f x := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp [t]
    field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left (by linarith only [h0,h1]) hg.le

/-- The factor holds on each rectangular torus and is attained on each. -/
theorem sharp (n : Axis → ℕ) [∀ j, NeZero (n j)] (i : Axis)
    (hν : ∀ p ∈ paths k, 0 ≤ ν p) (ht : ∑ p ∈ paths k, ν p = 1) (C : ℝ) :
    (∀ f : Box (dilate k n) → ℝ, (∑ x : Box n, (transfer k i ν f x)^2) ≤
        C * ∑ y, f y ^ 2) ↔ gain k i ν ≤ C := by
  refine ⟨fun h => ?_,fun h f => (operator_le hν ht f).trans
    (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _))⟩
  have H := h (load k i ν)
  simp_rw [row, sum_const,card_univ,nsmul_eq_mul,extremizer] at H
  have hc : 0 < (Fintype.card (Box n) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ (mul_pos hc (gain_pos (i := i) hν ht))
  linarith only [H]

end

/-- With at most as many choices as axial steps there is no strict gain,
independently of the orders or of the weights. -/
theorem sparse (i : Axis) {ν : Choice → ℝ} (hν : ∀ p ∈ paths k, 0 ≤ ν p)
    (ht : ∑ p ∈ paths k, ν p = 1)
    (hs : #((paths k).filter (fun p => ν p ≠ 0)) ≤ 2*k+1) : 1 ≤ gain k i ν := by
  let S := (paths k).filter (fun p => ν p ≠ 0)
  have he : ∑ p ∈ S, ν p = 1 := by
    rw [← ht]
    exact sum_subset (filter_subset _ _) fun p hp h => by simpa [S,hp] using h
  have hc := sq_sum_le_card_mul_sum_sq (s := S) (f := ν)
  rw [he,one_pow] at hc
  refine hc.trans (mul_le_mul (Nat.cast_le.mpr hs) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ => sq_nonneg _)) ?_
  refine sum_le_sum fun p hp => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mass_ge hν hp) (hν p hp)

/-- The uniform rule has a strictly smaller factor than one for every
nontrivial side. -/
theorem uniform (k : ℕ) (i : Axis) :
    gain k i (fun _ => (#(paths k) : ℝ)⁻¹) = ((2*k+1 : ℝ)^2)⁻¹ := by
  have hm (p : Choice) (hp : p ∈ paths k) :
      mass k i (fun _ => (#(paths k) : ℝ)⁻¹) p.1 =
      (2*k+1 : ℝ)⁻¹ ^ 3 := by
    have hc : #(fiber k i p.1) = 2*k+1 := by
      have hh := fiber_sum i (mem_product.mp hp).1 (fun _ => (1:ℝ))
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hh
      exact Nat.cast_injective (R := ℝ) hh.symm
    have he (z : Site) : same i z p.1 ↔ same i p.1 z :=
      ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
    rw [mass, ← sum_filter]
    have hs : ((paths k).filter (fun p' => same i p'.1 p.1)) = fiber k i p.1 ×ˢ univ := by
      ext z
      simp only [paths, mem_filter, mem_product, mem_univ, and_true,fiber,he]
    rw [hs,sum_const,card_product,hc,card_univ,nsmul_eq_mul,paths_card]
    simp only [Rank,Fintype.card_perm,Axis,Fintype.card_fin]
    norm_num
    field_simp
  unfold gain collision
  rw [sum_congr (s₂ := paths k) (g := fun _ => (#(paths k) : ℝ)⁻¹ *
    (2*k+1 : ℝ)⁻¹ ^ 3) rfl (fun p hp => by rw [hm p hp]),sum_const,nsmul_eq_mul,paths_card]
  push_cast
  field_simp

end Mettapedia.QuantumTheory.YangMills.CenteredTransverse
