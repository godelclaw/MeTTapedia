import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedFourth
import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedSoft

/-!
# Counting powers of translated curvature

The average of the four tiles over all sixteen translates acts on
arbitrary face arrays. Its sharp counting power factor is 4^(p−2).
At the quadratic endpoint the missing energy is exactly a sum of
local variances. Ordered path connectors make no contribution to
this linearized curvature map.
-/

noncomputable section
set_option autoImplicit false
open Finset Filter
open scoped Classical Topology

namespace Mettapedia.QuantumTheory.YangMills.MaxwellCurvatureAverage

open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open MaxwellAveragedBlock MaxwellAveragedFourth

variable {n : ℕ}

abbrev Face (n : ℕ) := Plaquette 4 n
abbrev Sample := Cell 4 × Fin 4

def tile (q : Face n) (k : Sample) : Face (doubleIndex n) :=
  (cellPoint q.1 k.1 + patchOffset q.2.1.1 q.2.1.2 k.2, q.2)

lemma sample_card : Fintype.card Sample = 64 := by norm_num [Sample, Cell]

lemma tile_plane (π : Plane 4) (f : Site 4 (doubleIndex n) → ℝ) :
    ∑ x : Site 4 n, ∑ k : Sample, f (tile (x,π) k).1 = 4 * ∑ y, f y := by
  simp only [Sample, Fintype.sum_prod_type, tile]
  calc
    _ = ∑ i : Fin 4, ∑ x : Site 4 n, ∑ ε : Cell 4,
            f (cellPoint x ε + patchOffset π.1.1 π.1.2 i) := by
      rw [sum_comm (s := (univ : Finset (Fin 4)))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp_rw [sum_cells_shift f]
      norm_num

theorem tile_sum (f : Face (doubleIndex n) → ℝ) :
    ∑ q : Face n, ∑ k : Sample, f (tile q k) = 4 * ∑ i, f i := by
  have h (π : Plane 4) :
      ∑ x : Site 4 n, ∑ k : Sample, f (tile (x,π) k) =
        4 * ∑ y : Site 4 (doubleIndex n), f (y, π) := by
    exact tile_plane π (fun y => f (y,π))
  change (∑ q : Site 4 n × Plane 4, ∑ k : Sample, f (tile q k)) =
    4 * ∑ i : Site 4 (doubleIndex n) × Plane 4, f i
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_comm, sum_comm (s := (univ : Finset (Site 4 (doubleIndex n)))), mul_sum]
  exact sum_congr rfl fun π _ => h π

def average (f : Face (doubleIndex n) → ℝ) (q : Face n) : ℝ :=
  (1 / 16 : ℝ) * ∑ k, f (tile q k)

lemma sum_average (f : Face (doubleIndex n) → ℝ) :
    ∑ q, average f q = 1/4 * ∑ i, f i := by
  simp only [average, ← mul_sum, tile_sum]
  ring

lemma curl_block (A : Link 4 (doubleIndex n) → ℝ) :
    curl (block A) = average (curl A) := by
  funext q
  rw [average, Fintype.sum_prod_type]
  exact curlAt_block A _ _ _

def multiscale (n : ℕ) : (j : ℕ) → (Face (scaleIndex n j) → ℝ) → Face n → ℝ
  | 0, f => f
  | j+1, f => multiscale n j (average f)

theorem ordered_curl (n : ℕ) : ∀ j (A : Link 4 (scaleIndex n j) → ℝ),
    curl (ordered n j A) = multiscale n j (curl A) := by
  have ht : ∀ j (A : Link 4 (scaleIndex n j) → ℝ),
      curl (iterate n j A) = multiscale n j (curl A) := by
    intro j
    induction j with
    | zero => intro A; rfl
    | succ j ih =>
      intro A
      rw [multiscale, iterate, ih]
      exact congrArg (multiscale n j) (curl_block (n := scaleIndex n j) A)
  intro j A
  obtain ⟨ψ,hψ,_⟩ := ordered_decomposition n j A 0
  rw [show gradient (0 : Site 4 (scaleIndex n j) → ℝ) = 0 by ext; simp [gradient], add_zero] at hψ
  rw [hψ, ← ht]
  funext q
  have h := curlAt_gradient ψ q.1 q.2.1.1 q.2.1.2
  change curlAt (iterate n j A + gradient ψ) q.1 q.2.1.1 q.2.1.2 =
    curlAt (iterate n j A) q.1 q.2.1.1 q.2.1.2
  simp only [curlAt, Pi.add_apply] at h ⊢
  linarith

def mass (p : ℝ) (f : Face n → ℝ) := ∑ i, |f i| ^ p

lemma local_power {p : ℝ} (hp : 1 ≤ p) (f : Face (doubleIndex n) → ℝ) (q : Face n) :
    |average f q| ^ p ≤ 4 ^ (p-2) / 4 * ∑ k, |f (tile q k)| ^ p := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow univ (fun k => f (tile q k)) hp
  rw [card_univ, sample_card] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [average, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 16),
    Real.mul_rpow (by norm_num) (abs_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg _)
    (abs_sum_le_sum_abs _ _) (by linarith : 0 ≤ p)).trans h) (by positivity)).trans_eq ?_
  rw [← mul_assoc, Real.rpow_sub_one (by norm_num), ← mul_div_assoc,
      ← Real.mul_rpow (by norm_num) (by norm_num), Real.rpow_sub (by norm_num)]
  norm_num
  left; ring

theorem power {p : ℝ} (hp : 1 ≤ p) (f : Face (doubleIndex n) → ℝ) :
    mass p (average f) ≤ 4 ^ (p-2) * mass p f := by
  unfold mass
  refine (sum_le_sum (s := univ) (fun q _ => local_power hp f q)).trans_eq ?_
  rw [← mul_sum, tile_sum (fun i => |f i| ^ p)]
  ring

theorem powers {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    ∀ j (f : Face (scaleIndex n j) → ℝ),
      mass p (multiscale n j f) ≤ ((4:ℝ) ^ (p-2)) ^ j * mass p f := by
  intro j
  induction j with
  | zero => intro f; simp only [multiscale, pow_zero, one_mul]; exact le_rfl
  | succ j ih =>
    intro f
    rw [multiscale, pow_succ, mul_assoc]
    exact (ih (average f)).trans (mul_le_mul_of_nonneg_left (power hp f) (by positivity))

theorem ordered_powers {p : ℝ} (hp : 1 ≤ p) (n j : ℕ)
    (A : Link 4 (scaleIndex n j) → ℝ) :
    mass p (curl (ordered n j A)) ≤ ((4:ℝ) ^ (p-2)) ^ j * mass p (curl A) := by
  rw [ordered_curl]
  exact powers hp _ _ _

theorem uniform_gain {p : ℝ} (hp : 1 ≤ p) (hp' : p < 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ n (f : Face (scaleIndex n j) → ℝ),
        mass p (multiscale n j f) ≤ ε * mass p f := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (4:ℝ) ^ (p-2))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  filter_upwards [h.eventually (gt_mem_nhds hε)] with j hj n f
  exact (powers hp n j f).trans (mul_le_mul_of_nonneg_right hj.le
    (sum_nonneg fun _ _ => by positivity))

lemma average_const (c : ℝ) :
    average (n := n) (fun _ => c) = fun _ => 4*c := by
  ext
  simp only [average, sum_const, card_univ, sample_card, nsmul_eq_mul]
  push_cast
  ring

/-- The factor on arbitrary face arrays is sharp. Constant fields need
not be exact on a torus, so this is a statement on arrays. -/
theorem sharp (p c : ℝ) :
    mass p (average (n := n) (fun _ => c)) =
      (4:ℝ) ^ (p-2) * mass (n := doubleIndex n) p (fun _ => c) := by
  have hc : ∑ _q : Face (doubleIndex n), (1:ℝ) = 16 * ∑ _q : Face n, (1:ℝ) := by
    have h := sum_average (n := n) (fun _ => 1)
    rw [average_const] at h
    simp only [sum_const, nsmul_eq_mul] at h ⊢
    linarith
  rw [average_const]
  unfold mass
  simp only [sum_const, nsmul_eq_mul, mul_one] at hc ⊢
  rw [hc, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    Real.mul_rpow (by norm_num) (abs_nonneg _), Real.rpow_sub (by norm_num)]
  norm_num
  ring

theorem sharp_all (p : ℝ) (n : ℕ) :
    ∀ j (c : ℝ), mass p (multiscale n j (fun _ => c)) =
      ((4:ℝ) ^ (p-2)) ^ j * mass (n := scaleIndex n j) p (fun _ => c) := by
  intro j
  induction j with
  | zero => intro c; simp only [multiscale,pow_zero,one_mul]; rfl
  | succ j ih =>
    intro c
    change mass p (multiscale n j (average (n := scaleIndex n j) (fun _ => c))) =
      ((4:ℝ) ^ (p-2)) ^ (j+1) * mass (n := doubleIndex (scaleIndex n j)) p (fun _ => c)
    rw [average_const, ih, pow_succ, mul_assoc]
    have h := sharp (n := scaleIndex n j) p c
    rw [average_const] at h
    rw [h]

def variance (f : Face (doubleIndex n) → ℝ) (q : Face n) : ℝ :=
  (1/4) * ∑ i, (f (tile q i) - average f q / 4)^2

lemma variance_eq (f : Face (doubleIndex n) → ℝ) (q : Face n) :
    variance f q = 1/4 * (∑ i, f (tile q i)^2) - average f q ^ 2 := by
  simp only [variance, sub_sq, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, sum_const, card_univ, sample_card, nsmul_eq_mul, average]
  push_cast
  ring

theorem deficit (f : Face (doubleIndex n) → ℝ) :
    (∑ q, average f q ^ 2) + (∑ q, variance f q) = ∑ i, f i ^ 2 := by
  simp_rw [variance_eq]
  rw [sum_sub_distrib, ← mul_sum, tile_sum (fun i => f i ^ 2)]
  ring

theorem energy_balance (A : Link 4 (doubleIndex n) → ℝ) :
    energy (block A) + ∑ q, variance (curl A) q = energy A := by
  unfold energy
  rw [curl_block]
  exact deficit _

def diff {d : ℕ} (f : Site d n → ℝ) (i : Fin d) (x : Site d n) :=
  f (x + step i) - f x

def directional {d : ℕ} (f : Site d n → ℝ) (i : Fin d) : ℝ :=
  ∑ x, diff f i x ^ 2

def along (f : Face n → ℝ) (π : Plane 4) :=
  directional (fun x => f (x,π)) π.1.1 + directional (fun x => f (x,π)) π.1.2

private lemma corners (a b c d t : ℝ) :
    (b-a)^2 + (c-a)^2 + (d-c)^2 + (d-b)^2 ≤
      4*((a-t)^2+(b-t)^2+(c-t)^2+(d-t)^2) := by
  linarith only [sq_nonneg (a+b-2*t), sq_nonneg (a+c-2*t),
    sq_nonneg (b+d-2*t), sq_nonneg (c+d-2*t)]

private lemma sides (f : Site 4 n → ℝ) (x : Site 4 n) (i j : Fin 4) (m : ℝ) :
    diff f i x ^ 2 + diff f j x ^ 2 + diff f i (x+step j) ^ 2 +
      diff f j (x+step i) ^ 2 ≤ 4 * ∑ k : Fin 4, (f (x+patchOffset i j k)-m)^2 := by
  simp [Fin.sum_univ_four, diff, patchOffset, add_right_comm x (step j) (step i)]
  rw [← add_assoc x (step i) (step j)]
  exact corners _ _ _ _ _

theorem along_bound (f : Face (doubleIndex n) → ℝ) (π : Plane 4) :
    along f π ≤ 8 * ∑ x, variance f (x,π) := by
  let v : Site 4 (doubleIndex n) → ℝ := fun x => f (x,π)
  let i := π.1.1
  let j := π.1.2
  let m : Site 4 n → ℝ := fun x => average f (x,π) / 4
  have h := sum_le_sum (s := univ) (fun x : Site 4 n => fun _ =>
    sum_le_sum (s := univ) fun ε : Cell 4 => fun _ => sides v (cellPoint x ε) i j (m x))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [sum_cells (fun x => diff v i x ^ 2), sum_cells (fun x => diff v j x ^ 2),
    sum_cells_shift (fun x => diff v i x ^ 2) (step j),
    sum_cells_shift (fun x => diff v j x ^ 2) (step i)] at h
  simp only [variance, Sample, Fintype.sum_prod_type, ← mul_sum]
  change directional v i + directional v j ≤
    8 * (1/4 * ∑ x : Site 4 n, ∑ ε : Cell 4, ∑ k : Fin 4,
      (v (cellPoint x ε + patchOffset i j k) - m x)^2)
  unfold directional
  linarith only [h]

def adj (f : Site 4 n → ℝ) (i : Fin 4) (x : Site 4 n) := f (x-step i) - f x

lemma by_parts (f g : Site 4 n → ℝ) (i : Fin 4) :
    ∑ x, diff f i x * g x = ∑ x, f x * adj g i x := by
  simp only [diff, adj, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (step i))]
  apply sum_congr rfl
  intro x _
  change f (x+step i) * g x = f (x+step i) * g (x+step i - step i)
  rw [add_sub_cancel_right]

lemma adj_sq (f : Site 4 n → ℝ) (i : Fin 4) :
    ∑ x, adj f i x ^ 2 = directional f i := by
  rw [← Equiv.sum_comp (Equiv.addRight (step i))]
  simp only [directional, diff, adj, Equiv.coe_addRight, add_sub_cancel_right]
  exact sum_congr rfl fun x _ => sub_sq_comm _ _

lemma cross (f g : Site 4 n → ℝ) (i j : Fin 4) :
    2 * ∑ x, diff f i x * diff g j x ≤ directional f j + directional g i := by
  have hc : adj (diff g j) i = diff (adj g i) j := by
    funext x
    unfold adj diff
    rw [sub_add_eq_add_sub]
    ring
  rw [by_parts, hc, show ∑ x, f x * diff (adj g i) j x =
    ∑ x, diff (adj g i) j x * f x from sum_congr rfl fun _ _ => mul_comm _ _, by_parts,
    ← adj_sq, ← adj_sq g, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  linarith only [sq_nonneg (adj f j x - adj g i x)]

def form (A : Link 4 n → ℝ) (i j : Fin 4) (x : Site 4 n) := curlAt A x i j

theorem closed (A : Link 4 n → ℝ) (i j k : Fin 4) (x : Site 4 n) :
    diff (form A i j) k x = diff (form A k j) i x + diff (form A i k) j x := by
  unfold diff form curlAt
  rw [add_right_comm x (step k) (step i), add_right_comm x (step k) (step j),
    add_right_comm x (step j) (step i)]
  ring

lemma three_dirs (A : Link 4 n → ℝ) (i j k : Fin 4) :
    2 * directional (form A i j) k ≤ directional (form A i j) i + directional (form A k j) k +
      (directional (form A i j) j + directional (form A i k) k) := by
  refine le_trans ?_ (add_le_add (cross (form A i j) (form A k j) k i)
    (cross (form A i j) (form A i k) k j))
  rw [← mul_add, ← sum_add_distrib]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← mul_add, ← closed, sq]

lemma along_all (f : Face (doubleIndex n) → ℝ) :
    (∑ π, along f π) ≤ 8 * ∑ q, variance f q := by
  rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset (Site 4 n))), mul_sum]
  exact sum_le_sum fun π _ => along_bound _ _

def roughness (f : Face n → ℝ) : ℝ :=
  ∑ π : Plane 4, ∑ k, directional (fun x => f (x,π)) k

private lemma sym_dirs (A : Link 4 n → ℝ) (i j k : Fin 4) :
    directional (form A i j) k = directional (form A j i) k := by
  unfold directional
  apply sum_congr rfl
  intro _ _
  unfold diff form curlAt
  ring


private lemma triple (A : Link 4 n → ℝ) (i j k : Fin 4) :
    directional (form A i j) k + directional (form A i k) j + directional (form A j k) i ≤
      directional (form A i j) i + directional (form A i j) j +
      directional (form A i k) i + directional (form A i k) k +
      directional (form A j k) j + directional (form A j k) k := by
  linarith only [three_dirs A i j k, three_dirs A i k j, three_dirs A j k i,
    sym_dirs A k j k, sym_dirs A j i i]

set_option maxHeartbeats 600000 in
theorem closed_roughness (A : Link 4 n → ℝ) :
    roughness (curl A) ≤ 3 * ∑ π, along (curl A) π := by
  change (∑ π : Plane 4, ∑ k, directional (form A π.1.1 π.1.2) k) ≤
    3 * ∑ π : Plane 4, (directional (form A π.1.1 π.1.2) π.1.1 +
      directional (form A π.1.1 π.1.2) π.1.2)
  simp only [PathBlock.sum_plane_four, Fin.sum_univ_four]
  linarith only [triple A 0 1 2, triple A 0 1 3, triple A 0 2 3, triple A 1 2 3]

theorem roughness_deficit (A : Link 4 (doubleIndex n) → ℝ) :
    roughness (curl A) ≤ 24 * (energy A - energy (block A)) := by
  linarith only [energy_balance A, along_all (curl A), closed_roughness A]

private lemma plane_sq (f : Face (doubleIndex n) → ℝ) (π : Plane 4) :
    ∑ x, average f (x,π)^2 ≤ ∑ y, f (y,π)^2 := by
  have h := sum_le_sum (s := univ) (fun x : Site 4 n => fun _ =>
    show 0 ≤ variance f (x,π) by unfold variance; positivity)
  simp_rw [variance_eq] at h
  rw [sum_const_zero, sum_sub_distrib, ← mul_sum] at h
  have ht := tile_plane π (fun y => f (y,π)^2)
  change ∑ x : Site 4 n, ∑ k, f (tile (x,π) k)^2 = _ at ht
  linarith only [h, ht]

theorem directional_average (f : Face (doubleIndex n) → ℝ) (π : Plane 4) (i : Fin 4) :
    directional (fun x => average f (x,π)) i ≤ 4 * directional (fun x => f (x,π)) i := by
  let v : Site 4 (doubleIndex n) → ℝ := fun x => f (x,π)
  let w : Face (doubleIndex n) → ℝ :=
    fun q => diff v i q.1 + diff v i (q.1 + step i)
  have he (x : Site 4 n) : diff (fun y => average f (y,π)) i x = average w (x,π) := by
    unfold diff average
    rw [← mul_sub, ← sum_sub_distrib]
    refine congrArg (fun r : ℝ => (1 / 16 : ℝ) * r) ?_
    apply sum_congr rfl
    intro k _
    simp only [tile, cellPoint_step, w, diff, v]
    rw [add_right_comm (cellPoint x k.1 + step i) (step i), add_right_comm (cellPoint x k.1)
      (step i) (patchOffset _ _ k.2)]
    ring
  unfold directional
  simp_rw [he]
  refine (plane_sq w π).trans ?_
  have h := sum_le_sum (s := univ) fun x : Site 4 (doubleIndex n) => fun _ =>
    show w (x,π)^2 ≤ 2 * diff v i x ^ 2 + 2 * diff v i (x+step i) ^ 2 by
      unfold w
      linarith only [sq_nonneg (diff v i x - diff v i (x+step i))]
  have hs : ∑ x, diff v i (x + step i) ^ 2 = ∑ x, diff v i x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (step i)) (fun x => diff v i x ^ 2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs] at h
  change _ ≤ 4 * ∑ x, diff v i x ^ 2
  linarith only [h]

lemma along_average (f : Face (doubleIndex n) → ℝ) :
    (∑ π, along (average f) π) ≤ 32 * ∑ q, variance f q := by
  calc
    _ ≤ 4 * ∑ π, along f π := by
      rw [mul_sum]
      apply sum_le_sum
      intro π _
      unfold along
      rw [mul_add]
      exact add_le_add (directional_average _ _ _) (directional_average _ _ _)
    _ ≤ _ := by linarith only [along_all f]

lemma diff_sq (w : Site 4 n → ℝ) (i : Fin 4) :
    directional w i ≤ 4 * ∑ x, w x ^ 2 := by
  have hs : ∑ x, w (x + step i) ^ 2 = ∑ x, w x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (step i)) (fun x => w x ^ 2)
  calc
    _ ≤ ∑ x, (2 * w (x + step i)^2 + 2 * w x ^ 2) := by
      apply sum_le_sum
      intro x _
      unfold diff
      linarith only [sq_nonneg (w (x + step i) + w x)]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs]
      ring

lemma perturbed_plane (f u v : Site 4 n → ℝ) (i j : Fin 4) :
    ∑ x, (f x + (diff v i x - diff u j x))^2 ≤
      ∑ x, f x ^ 2 + (directional f i + directional f j) / 64 +
        72 * (∑ x, v x ^ 2 + ∑ x, u x ^ 2) := by
  have h (x : Site 4 n) :
      (f x + (diff v i x - diff u j x))^2 ≤
        f x ^ 2 + 2 * (diff v i x * f x) - 2 * (diff u j x * f x) +
        2 * diff v i x ^ 2 + 2 * diff u j x ^ 2 := by
    linarith only [sq_nonneg (diff v i x + diff u j x)]
  have he (x : Site 4 n) :
      2 * (v x * adj f i x) - 2 * (u x * adj f j x) ≤
        (adj f i x ^ 2 + adj f j x ^ 2) / 64 + 64 * (v x ^ 2 + u x ^ 2) := by
    linarith only [sq_nonneg (adj f i x - 64*v x), sq_nonneg (adj f j x + 64*u x)]
  have h1 := sum_le_sum (s := univ) (fun x _ => h x)
  have h2 := sum_le_sum (s := univ) (fun x _ => he x)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, by_parts, adj_sq] at h1 h2
  have h3 := diff_sq v i
  have h4 := diff_sq u j
  unfold directional at *
  linarith only [h1,h2,h3,h4]

theorem perturbed (f : Face n → ℝ) (w : Link 4 n → ℝ) :
    ∑ q, (f q + curl w q)^2 ≤
      (∑ q, f q^2) + (∑ π, along f π) / 64 + 216 * ∑ a, w a ^ 2 := by
  let W (i : Fin 4) := ∑ x : Site 4 n, w (x,i)^2
  have hc : ∑ π : Plane 4, (W π.1.2 + W π.1.1) = 3 * ∑ i, W i := by
    simp only [PathBlock.sum_plane_four, Fin.sum_univ_four]
    ring
  have h (π : Plane 4) : ∑ x : Site 4 n, (f (x,π) + curl w (x,π))^2 ≤
      (∑ x, f (x,π) ^ 2) + along f π / 64 + 72 * (W π.1.2 + W π.1.1) := by
    refine le_trans (le_of_eq ?_) (perturbed_plane (fun x => f (x,π))
      (fun x => w (x,π.1.1)) (fun x => w (x,π.1.2)) π.1.1 π.1.2)
    apply sum_congr rfl
    intro x _
    unfold curl curlAt diff
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_comm, sum_comm (f := fun x : Site 4 n => fun π => f (x,π)^2),
    sum_comm (f := fun x : Site 4 n => fun i => w (x,i)^2)]
  refine (sum_le_sum (s := univ) (fun π _ => h π)).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_div, hc]
  unfold W
  ring

theorem soft_step (f : Face (doubleIndex n) → ℝ) (w : Link 4 n → ℝ) :
    (∑ q, (average f q + curl w q)^2) + (∑ q, variance f q) / 2 ≤
      (∑ q, f q ^ 2) + 216 * ∑ a, w a ^ 2 := by
  linarith only [deficit f, along_average f, perturbed (average f) w]

theorem soft_energy (A : Link 4 (doubleIndex n) → ℝ) (w : Link 4 n → ℝ) :
    energy (block A + w) + roughness (curl A) / 48 ≤
      energy A + 216 * ∑ a, w a ^ 2 := by
  have he : curl (block A + w) = average (curl A) + curl w := by
    rw [← curl_block]
    funext q
    simp only [curl, curlAt, Pi.add_apply]
    ring
  have h := roughness_deficit A
  have hv := energy_balance A
  unfold energy at h hv ⊢
  rw [he]
  simp only [Pi.add_apply]
  linarith only [soft_step (curl A) w, h, hv]

open MaxwellAveragedSoft (History finest coarse penalty mismatch actual_block_mod_gradient)

/-- Sum over every incoming scale, omitting only the final field. -/
def accumulated (n : ℕ) : (j : ℕ) → History n j → ℝ
  | 0,_ => 0
  | j+1,h => accumulated n j h.2 + roughness (curl h.1)

/-- The coefficient of the incoming energy is exactly one, even with
independent link errors at all intermediate steps. The term on the
left controls variation of curvature in all four directions. -/
theorem history (n : ℕ) : ∀ j (h : History n j),
    energy (coarse n j h) + accumulated n j h / 48 ≤
      energy (finest n j h) + 216 * penalty (fun _ A => MaxwellAveragedGap.block A) n j h := by
  intro j
  induction j with
  | zero =>
    intro h
    simp only [finest, coarse, accumulated, penalty, zero_div, mul_zero, add_zero]
    exact le_rfl
  | succ j ih =>
    intro h
    let Q := fun (n : ℕ) (A : Link 4 (doubleIndex n) → ℝ) => MaxwellAveragedGap.block A
    obtain ⟨ψ,hψ⟩ := actual_block_mod_gradient (scaleIndex n j) h.1
    have he : finest n j h.2 = block h.1 + mismatch Q n j h + gradient ψ := by
      unfold mismatch Q
      rw [hψ]
      abel
    have hh := ih h.2
    rw [he, energy_add_gradient] at hh
    have hs := soft_energy h.1 (mismatch Q n j h)
    change energy (coarse n j h.2) + (accumulated n j h.2 + roughness (curl h.1)) / 48 ≤
      energy h.1 + 216 * (penalty Q n j h.2 + MaxwellAveragedGap.mass (mismatch Q n j h))
    unfold MaxwellAveragedGap.mass
    change energy (coarse n j h.2) + accumulated n j h.2 / 48 ≤
      energy (block h.1 + mismatch Q n j h) + 216 * penalty Q n j h.2 at hh
    linarith! only [hh,hs]

end Mettapedia.QuantumTheory.YangMills.MaxwellCurvatureAverage
