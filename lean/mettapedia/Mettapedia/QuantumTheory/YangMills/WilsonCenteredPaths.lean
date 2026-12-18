import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mettapedia.QuantumTheory.YangMills.CenteredConnectors
import Mettapedia.Analysis.PositiveDirectionUpdate

/-!
# Directional updates in centered odd cells

Average over all translated paths and all connector orders before
normalizing a row. At the center, the axial returns replace opposite
departures. Elsewhere the change of a path is charged once per visit
to the affected site. The common estimates include the three-site and
five-site rules, with errors measured before polar normalization.

The row estimates work in any real inner product space, including
quaternions after a change of gauge frame.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace
open Finset

namespace Mettapedia.QuantumTheory.YangMills.WilsonCenteredPaths

open CenteredConnectors
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Comparison of two polar directions when both radii have a common lower bound. -/
theorem polar {u v : E} {r s b : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hb : 0 ≤ b) (hr : b ≤ r) (hs : b ≤ s) :
    b * ‖u-v‖ ≤ ‖r • u - s • v‖ := by
  have hr' := hb.trans hr
  have hs' := hb.trans hs
  have he : ‖r • u - s • v‖ ^ 2 = (r - s) ^ 2 + r*s*‖u-v‖^2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, norm_smul, hu, hv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hr', abs_of_nonneg hs']
    ring
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [he, mul_pow, sq b]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hr hs hb hr') (sq_nonneg _)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

private lemma radial {u x : E} {r ε : ℝ} (hu : ‖u‖ = 1)
    (hr : 0 ≤ r) (hx : ‖r • u - x‖ ≤ ε) : ‖x‖ ≤ ε + r := by
  have he := norm_le_norm_sub_add x (r • u)
  rw [norm_sub_rev, norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hr, mul_one] at he
  linarith

omit [InnerProductSpace ℝ E] in
private lemma apart (u v x y : E) :
    ‖u-v‖ ≤ ‖u-x‖ + ‖v-y‖ + ‖x-y‖ := by
  have h := norm_le_norm_sub_add (u-v) (x-y)
  rw [show (u-v)-(x-y) = (u-x)-(v-y) by abel] at h
  exact h.trans (add_le_add_left (norm_sub_le _ _) _)

/-- The diameter is halved up to the kernel and background error. The number
thirteen allows ten encounters in the connector and three in the straight part. -/
theorem off_center {u v w : E} {r s d ε : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ 2) (hε : ε ≤ 1)
    (hx : ‖r • u - (81:ℝ) • w‖ ≤ 13 * d + ε)
    (hy : ‖s • v - (81:ℝ) • w‖ ≤ 13 * d + ε) :
    ‖u-v‖ ≤ d/2 + ε/27 := by
  have e : ‖(81:ℝ) • w‖ = 81 := by rw [norm_smul, hw]; norm_num
  have hr' : 54 ≤ r := by linarith [radial hu hr hx]
  have hs' : 54 ≤ s := by linarith [radial hv hs hy]
  have h := apart (r • u) (s • v) ((81:ℝ) • w) ((81:ℝ) • w)
  rw [sub_self, norm_zero] at h
  linarith [polar hu hv (by norm_num : (0:ℝ) ≤ 54) hr' hs']

def average (k : ℕ) (f : Choice → E) : E :=
  (#(paths k) : ℝ)⁻¹ • ∑ p ∈ paths k, f p

private lemma paths_pos (k : ℕ) : 0 < (#(paths k) : ℝ) := by
  rw [paths_card]
  positivity

private lemma hit_sub (k : ℕ) (x : Site) : hitting k x ⊆ paths k := by
  intro p hp
  exact mem_product.mpr ⟨(mem_moved.mp (mem_filter.mp hp).1).2, mem_univ _⟩

private lemma sum_events {A B : Finset Choice} (h : A ⊆ B)
    {G : Type*} [AddCommMonoid G] (a : G) :
    (∑ p ∈ B, if p ∈ A then a else 0) = #A • a := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h, sum_const]

/-- An encounter costs at most d in chord distance. The two tests
allow a visit on each of the connector and the straight segment. -/
theorem off_center_average {k : ℕ} (hk : 1 ≤ k) {x : Site} (hx : x ≠ 0) (i : Axis)
    {f : Choice → E} {w : E} {d : ℝ} (hd : 0 ≤ d)
    (hf : ∀ p ∈ paths k, ‖f p - w‖ ≤
      (if p ∈ hitting k x then d else 0) + (if p ∈ transverse k x i then d else 0)) :
    ‖average k f - w‖ ≤ 13/81 * d := by
  have hp := paths_pos k
  have he : average k f - w = (#(paths k) : ℝ)⁻¹ • (∑ p ∈ paths k, (f p - w)) := by
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
      inv_smul_smul₀ hp.ne', average]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_add_distrib, sum_events (hit_sub k x), sum_events (show transverse k x i ⊆ paths k from filter_subset _ _),
    nsmul_eq_mul, nsmul_eq_mul]
  have hc : (81:ℝ) * (#(hitting k x) + (#(transverse k x i):ℝ)) ≤
      13 * #(paths k) := by exact_mod_cast off_center_count hk hx i
  linarith [mul_le_mul_of_nonneg_right hc hd]

/-- Two rows with controlled visit costs and perturbations of at most
ε before polar normalization. -/
theorem off_center_polar {u v w x y : E} {r s d ε : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : 0 ≤ d) (hd' : d ≤ 2) (hε : ε ≤ 1/81)
    (hx : ‖x - w‖ ≤ 13/81 * d) (hy : ‖y - w‖ ≤ 13/81 * d)
    (hu' : ‖r • u - x‖ ≤ ε) (hv' : ‖s • v - y‖ ≤ ε) :
    ‖u-v‖ ≤ d/2 + 3*ε := by
  have he {t : ℝ} {a b : E} (h : ‖a - w‖ ≤ 13/81 * d) (h' : ‖t • b - a‖ ≤ ε) :
      ‖(81*t) • b - (81:ℝ) • w‖ ≤ 13*d + 81*ε := by
    rw [mul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith [norm_sub_le_norm_sub_add_norm_sub (t • b) a w]
  have hh := off_center hu hv hw (by positivity) (by positivity) hd hd' (by linarith)
    (he hx hu') (he hy hv')
  linarith

/-- The expected central row with the k opposite axial returns cancelled. -/
def centralMean (k : ℕ) (a : Fin 8 → E) (i i' : Fin 8) :=
  let n : ℝ := (2*(k:ℝ)+1)^4
  ((n-1)/(8*n)) • (∑ j, a j) + (((k+1:ℝ)/n) • a i - ((k:ℝ)/n) • a i')

/-- Central contribution of one displacement and rank ordering. The zero
translate departs in direction i. A reversal replaces the opposite head. -/
def centralTerm (k : ℕ) (a : Fin 8 → E) (i : Fin 8) (μ : Axis) (s : ℤ)
    (p : Choice) : E :=
  if p.1 = 0 ∨ p ∈ reversals k μ s then a i
  else ∑ j, if p ∈ hitting k (direction j) then a j else 0

omit [InnerProductSpace ℝ E] in
private lemma central_split (k : ℕ) (a : Fin 8 → E) (i i' : Fin 8) (μ : Axis)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hi : step μ s = direction i') (p : Choice) :
    centralTerm k a i μ s p =
      (∑ j, if p ∈ hitting k (direction j) then a j else 0) +
      ((if p.1 = 0 then a i else 0) +
      (if p ∈ reversals k μ s then a i - a i' else 0)) := by
  have hn {j : Fin 8} (h : p ∈ hitting k (direction j)) : p.1 ≠ 0 :=
    (mem_moved.mp (mem_filter.mp h).1).1
  have ht : p ∈ reversals k μ s → p ∈ hitting k (direction i') :=
    hi ▸ (fun h => reversal_departure k μ hs h)
  by_cases hp : p ∈ reversals k μ s
  · have he : (∑ j, if p ∈ hitting k (direction j) then a j else 0) = a i' := by
      rw [sum_eq_single i']
      · simp [ht hp]
      · intro j _ hj
        have hne : p ∉ hitting k (direction j) := by
          intro h
          apply hj
          apply card_le_one.mp (encounters_le_one first_ne p) j _ i'
          · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (ht hp)).2⟩
          · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
        simp [hne]
      · simp
    rw [he]
    simp [centralTerm, hp, hn (ht hp)]
  by_cases hz : p.1 = 0
  · have hh (j : Fin 8) : p ∉ hitting k (direction j) := fun h => hn h hz
    simp [centralTerm, hz, hp, hh]
  · simp [centralTerm, hp, hz]

omit [InnerProductSpace ℝ E] in
private lemma zero_departure (k : ℕ) (a : E) :
    (∑ p ∈ paths k, if p.1 = 0 then a else 0) = 24 • a := by
  have he : (paths k).filter (fun p => p.1 = 0) = ({0} : Finset Site) ×ˢ (univ : Finset Rank) := by
    ext p
    have hm : (0 : Site) ∈ tile k := mem_tile.mpr (by simp)
    simp [paths, and_comm]
    aesop
  rw [← sum_filter, he, sum_const, card_product, card_singleton, card_univ,
    Fintype.card_perm, Fintype.card_fin]
  rfl

theorem central_average (k : ℕ) (a : Fin 8 → E) (i i' : Fin 8) (μ : Axis)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (hi : step μ s = direction i') :
    average k (centralTerm k a i μ s) = centralMean k a i i' := by
  have ht := (reversal_departure k μ hs).trans (hit_sub k _)
  have he : 1 ≤ (2*k+1)^4 := Nat.one_le_pow _ _ (by omega)
  unfold average
  simp_rw [central_split k a i i' μ hs hi]
  rw [sum_add_distrib, sum_comm, sum_add_distrib, zero_departure, sum_events ht,
    reversal_count k μ hs, paths_card]
  simp_rw [sum_events (hit_sub k _), departure_count, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [← smul_sum]
  unfold centralMean
  push_cast [Nat.cast_sub he]
  simp only [smul_add, smul_sub, smul_smul, div_eq_mul_inv, mul_inv_rev]
  module

theorem central_radius {a : Fin 8 → E} {d : ℝ} (k : ℕ)
    (ha : ∀ i, ‖a i‖ = 1) (hd : d ≤ 11/10) (hc : ∀ i j, ‖a i - a j‖ ≤ d)
    (i i' : Fin 8) : 79/200 ≤ ‖centralMean k a i i'‖ := by
  have hb (j : Fin 8) : (79:ℝ)/200 ≤ ⟪a i,a j⟫ := by
    have h := (sq_le_sq₀ (norm_nonneg (a i-a j)) (by norm_num : (0:ℝ) ≤ 11/10)).mpr
      ((hc i j).trans hd)
    rw [norm_sub_sq_real, ha, ha] at h
    linarith
  have ht := sum_le_sum (s := univ) (fun j _ => hb j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at ht
  have hi : ⟪a i,a i'⟫ ≤ 1 := by
    simpa only [ha, one_mul] using real_inner_le_norm (a i) (a i')
  have he : ⟪a i,centralMean k a i i'⟫ ≤ ‖centralMean k a i i'‖ := by
    simpa only [ha, one_mul] using real_inner_le_norm (a i) (centralMean k a i i')
  refine le_trans ?_ he
  rw [centralMean, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha, inner_sum]
  let n : ℝ := (2*(k:ℝ)+1)^4
  have hn : 1 ≤ n := one_le_pow₀ (by linarith [(Nat.cast_nonneg (α := ℝ) k)])
  have hnp : 0 < n := by linarith
  have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ (n-1)/(8*n) from
    div_nonneg (by linarith) (by positivity))
  have hi' := mul_le_mul_of_nonneg_left hi (show 0 ≤ (k:ℝ)/n by positivity)
  have he' : (n-1)/(8*n) * 8 + ((k:ℝ)+1)/n - k/n = 1 := by
    field_simp
    ring
  change _ ≤ (n-1)/(8*n) * _ + (((k:ℝ)+1)/n * _ - k/n * _)
  linarith [show 0 ≤ 1/n by positivity, show ((k:ℝ)+1)/n - k/n = 1/n by ring]

private lemma central_apart {a : Fin 8 → E} {d : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hc : ∀ i j, ‖a i - a j‖ ≤ d) (i i' j j' : Fin 8) :
    ‖centralMean k a i i' - centralMean k a j j'‖ ≤ d/27 := by
  let n : ℝ := (2*(k:ℝ)+1)^4
  have hd := (norm_nonneg _).trans (hc i j)
  have hp : (27:ℝ) ≤ (2*(k:ℝ)+1)^3 := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    rw [show (27:ℝ) = 3^3 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by linarith :
      3 ≤ 2*(k:ℝ)+1) 3
  have he : ((k:ℝ)+1)/n + k/n ≤ 1/27 := by
    have hn : 0 < n := by unfold n; positivity
    rw [← add_div, div_le_div_iff₀ hn (by norm_num)]
    unfold n
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*(k:ℝ)+1 by positivity)]
  let b := ((k:ℝ)+1)/n
  let c := (k:ℝ)/n
  have hb : 0 ≤ b := by unfold b n; positivity
  have hp' : 0 ≤ c := by unfold c n; positivity
  rw [centralMean, centralMean, add_sub_add_left_eq_sub,
    show b • a i - c • a i' - (b • a j - c • a j') =
      b • (a i - a j) - c • (a i' - a j') by rw [smul_sub, smul_sub]; abel]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb,
    abs_of_nonneg hp']
  refine (add_le_add (mul_le_mul_of_nonneg_left (hc i j) hb)
    (mul_le_mul_of_nonneg_left (hc i' j') hp')).trans ?_
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right he hd).trans (by linarith)

/-- A regular outward list at the center remains regular and contracts,
with the same constants for every odd side at least three. -/
theorem center_polar {a : Fin 8 → E} {u v : E} {r s d ε : ℝ} {i i' j j' : Fin 8}
    {k : ℕ} (hk : 1 ≤ k) (ha : ∀ i, ‖a i‖ = 1) (hd : d ≤ 11/10)
    (hc : ∀ i j, ‖a i - a j‖ ≤ d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (hε : ε ≤ 1/81)
    (hx : ‖r • u - centralMean k a i i'‖ ≤ ε)
    (hy : ‖s • v - centralMean k a j j'‖ ≤ ε) :
    ‖u-v‖ ≤ d/10 + 27/5 * ε := by
  have hr' : 10/27 ≤ r := by linarith [central_radius k ha hd hc i i', radial hu hr hx]
  have hs' : 10/27 ≤ s := by linarith [central_radius k ha hd hc j j', radial hv hs hy]
  linarith [apart (r • u) (s • v) (centralMean k a i i') (centralMean k a j j'),
    polar hu hv (by norm_num : (0:ℝ) ≤ 10/27) hr' hs', central_apart hk hc i i' j j']

/-- The probability of using a specified shared link is at most 1/27.
Here the other links are expressed in the new outward frames and their
variation is included in ε. -/
theorem shared {u w : E} {r d ε : ℝ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hr : 0 ≤ r) (hd : d ≤ 2) (hε : ε ≤ 1/6)
    (hx : ‖r • u - w‖ ≤ d/27 + ε) :
    ‖u-w‖ ≤ d/20 + 27/20 * ε := by
  have hr' : 20/27 ≤ r := by linarith [radial hu hr hx]
  have h := polar hu hw (by norm_num : (0:ℝ) ≤ 20/27) hr' (by norm_num : (20:ℝ)/27 ≤ 1)
  rw [one_smul] at h
  linarith

/-- Unnormalized central row for the three-site rule. -/
def centralRow (a : Fin 8 → E) (i i' : Fin 8) :=
  (10:ℝ) • (∑ j, a j) + ((2:ℝ) • a i - a i')

private lemma three_scale (a : Fin 8 → E) (i i' : Fin 8) {u : E} {r ε : ℝ}
    (h : ‖r • u - centralRow a i i'‖ ≤ ε) :
    ‖(r/81) • u - centralMean 1 a i i'‖ ≤ ε/81 := by
  have he : (r/81) • u - centralMean 1 a i i' =
      (1/81:ℝ) • (r • u - centralRow a i i') := by
    unfold centralMean centralRow
    push_cast
    module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith

/-- Specialization to the unnormalized three-site row. -/
theorem center {a : Fin 8 → E} {u v : E} {r s d ε : ℝ} {i i' j j' : Fin 8}
    (ha : ∀ i, ‖a i‖ = 1) (hd : d ≤ 11/10) (hc : ∀ i j, ‖a i - a j‖ ≤ d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 ≤ r) (hs : 0 ≤ s) (hε : ε ≤ 1)
    (hx : ‖r • u - centralRow a i i'‖ ≤ ε)
    (hy : ‖s • v - centralRow a j j'‖ ≤ ε) :
    ‖u-v‖ ≤ d/10 + ε/15 := by
  have hh := center_polar (by decide : 1 ≤ (1 : ℕ)) ha hd hc hu hv
    (by positivity) (by positivity) (by linarith) (three_scale a i i' hx) (three_scale a j j' hy)
  linarith

/-- For antipodal departures the center can retain a full defect.
The row is parallel to its incoming direction with positive length
equal to the inverse cube of the side. -/
theorem antipodal (k : ℕ) {a : Fin 8 → E} (hz : ∑ j, a j = 0)
    {i i' : Fin 8} (hi : a i' = -a i) :
    centralMean k a i i' = ((2*(k:ℝ)+1)^3)⁻¹ • a i := by
  dsimp only [centralMean]
  rw [hz, smul_zero, zero_add, hi, smul_neg, sub_neg_eq_add, ← add_smul]
  congr 1
  field_simp
  ring

/-- Stability around a nonvanishing row. Only the reference radius needs
a positive lower bound. -/
theorem compare_row {u v : E} {r b ε : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hr : 0 ≤ r) (hb : 0 < b) (he : ‖r • u - b • v‖ ≤ ε) :
    ‖u - v‖ ≤ 2*ε/b := by
  have ht := abs_norm_sub_norm_le (r • u) (b • v)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hr, abs_of_pos hb, hu, hv, mul_one, mul_one] at ht
  have hs := norm_sub_le_norm_sub_add_norm_sub (b • u) (r • u) (b • v)
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hb, abs_sub_comm b, hu, mul_one] at hs
  rw [le_div_iff₀ hb]
  linarith

end Mettapedia.QuantumTheory.YangMills.WilsonCenteredPaths
