import Mettapedia.QuantumTheory.YangMills.CenteredTileEscape
import Mettapedia.QuantumTheory.YangMills.RepairFlux

/-!
# Strict contraction on a bounded output box after repair

Use the in-plane escape estimate if all contributing input faces are
small. Otherwise a single large face pays a definite fraction of the
bounded input reserve by the local cubic estimate. Both alternatives
refer to the original input and the actual realized Haar discrepancy.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {k r : ℕ} (D : Scheme k) {n : Axis → ℕ} [∀ i, NeZero (n i)]
    (G : Finset (Box n))

def cutoff := min (D.T.θ/2) (Exchange.radius k)

theorem cutoff_pos : 0 < D.cutoff :=
  lt_min (half_pos D.T.θ_pos) (radius_pos k)

omit [∀ i, NeZero (n i)] in
theorem guard_contains {I : Finset (Box (dilate k n))}
    {x : Box (dilate k n)} (hx : x ∈ parents k G) :
    box (D.R+4) x ⊆ D.guard I G :=
  fun _ hy => mem_biUnion.mpr ⟨x,mem_union_right _ hx,hy⟩

theorem small_energy (U : Field (Box n) SU2)
    (hu : ∀ x ∈ G, ∀ i j, front U x i j ≤ D.cutoff) :
    energy k U G ≤ budget k D.q U G := by
  refine D.q.dual (2*k+1) 7 G _ (density_nn k U) (fun _ _ => le_rfl) ?_
  intro y
  have hb (x) (hx : x ∈ G ∩ box 7 y) : Exchange.density k U x ≤ 16 * D.T.θ^2 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (corrected_le k (front_nn _ _ _ _)).trans (pow_le_pow_left₀ (front_nn _ _ _ _)
        ((hu x (mem_inter.mp hx).1 i j).trans (le_trans (min_le_left _ _)
          (half_le_self D.T.θ_pos.le))) 2)) ?_
    norm_num [Axis]
    linarith
  have hh := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hh
  have hc : ((G ∩ box 7 y).card : ℝ) ≤ 15^4 := by
    exact_mod_cast (card_le_card inter_subset_right).trans (CoverBox.card 7 y)
  have he := mul_le_mul_of_nonneg_right hc (show 0 ≤ 16*D.T.θ^2 by positivity)
  linarith only [hh,he,D.paid]

theorem untouched (hn : ∀ i, 2*D.m < dilate k n i)
    (rank : Box (dilate k n) ↪ ℕ) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2)
    (hp : D.T.prob U A ≠ 0)
    (hu : ∀ x ∈ D.incoming G true, ∀ i j, front U x i j ≤ D.cutoff)
    {x} (hx : x ∈ parents k G) (i j : Axis) :
    front (D.replaced rank A U) x i j = front U x i j := by
  apply front_off hn
  intro hh
  obtain ⟨o,ho,hxo⟩ := mem_biUnion.mp hh
  have hl := (Test.checked hp (Test.mem_chosen.mp ho).1).1
  obtain ⟨y,hy,a,b,h⟩ := positive_peak U o
  have hyx := CoverBox.add (CoverBox.symm hxo) hy
  rw [show D.R+2+2 = D.R+4 by omega] at hyx
  rw [h] at hl
  exact hl.not_ge ((hu y (D.guard_contains G hx hyx) a b).trans (min_le_left _ _))

theorem regular_gain (hn : ∀ i, 2*D.m < dilate k n i)
    (rank : Box (dilate k n) ↪ ℕ) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0)
    (hu : ∀ x ∈ D.incoming G true, ∀ i j, front U x i j ≤ D.cutoff)
    {z : Box n} (hr : ∀ i, 2*r+1 < n i) (hg : G ⊆ box r z) :
    budget k D.q V G ≤ retention k r * budget k D.q U (D.incoming G true) +
      discrepancyCost k * patchNoise k n (D.replaced rank A U) V G := by
  let W := D.replaced rank A U
  let P := parents k G
  have hh : P ⊆ D.incoming G true :=
    fun x hx => D.guard_contains G hx (CoverBox.center _ _)
  have hf (x) (hx : x ∈ P) (i j) : front W x i j = front U x i j :=
    D.untouched G hn rank A U hp hu hx i j
  have hsmall (x) (hx : x ∈ P) (i j) : front W x i j ≤ Exchange.radius k := by
    rw [hf x hx]
    exact (hu x (hh hx) i j).trans (min_le_right _ _)
  have hc := local_contraction W V P G D.odd (parents_include k G) P
    (Subset.refl _) hsmall hr hg
  rw [show energy k W (P \ P) = 0 by simp [energy],mul_zero,add_zero] at hc
  have he : energy k W P = energy k U P :=
    sum_congr rfl fun x hx => by simp only [Exchange.density,hf x hx]
  have hle : energy k W P ≤ budget k D.q U (D.incoming G true) := by
    rw [he]
    exact le_trans (sum_le_sum_of_subset_of_nonneg hh (fun x _ _ => density_nn k U x))
      (D.small_energy _ _ hu)
  exact (D.q.upper (2*k+1) 7 G _).trans (hc.trans (add_le_add
    (mul_le_mul_of_nonneg_left hle (retention_bounds k r).1.le) le_rfl))

def span (r : ℕ) :=
  (2*k+1)*r + patchRadius k + (D.R+4) + 14 + (D.l+7) + (D.R+4)

omit [∀ i, NeZero (n i)] in
private theorem inflate {j h : ℕ} {S : Finset (Box n)} {x : Box n}
    (hs : S ⊆ box j x) : S.biUnion (box h) ⊆ box (j+h) x := by
  intro z hz
  obtain ⟨y,hy,hyz⟩ := mem_biUnion.mp hz
  exact CoverBox.add (hs hy) hyz

omit [∀ i, NeZero (n i)] in
theorem incoming_span {z : Box n} (hg : G ⊆ box r z) :
    D.incoming G true ⊆ box (D.span r) (anchor k n z) := by
  let d := (2*k+1)*r + patchRadius k
  let y := anchor k n z
  have hh : parents k G ⊆ box d y := by
    intro x hx
    obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp hx
    exact CoverBox.add (spread_box k r (hg hu)) hu'
  have hl : D.guard ∅ G ⊆ box (d + (D.R+4)) y := by
    apply inflate
    simpa [buffer] using hh
  have hj : D.near G ⊆ box (d+(D.R+4)+14) y := inflate hl
  change (D.buffer (D.near G) G).biUnion (box (D.R+4)) ⊆
    box (d+(D.R+4)+14+(D.l+7)+(D.R+4)) y
  exact inflate (union_subset (inflate hj) (hh.trans (CoverBox.mono (by omega) _)))

def ceiling (r : ℕ) := 64 * (((2*D.span r+1)^4 : ℕ) : ℝ)

theorem ceiling_pos (r : ℕ) : 0 < D.ceiling r := by unfold ceiling; positivity

theorem bounded (U : Field (Box (dilate k n)) SU2)
    {z : Box n} (hg : G ⊆ box r z) :
    budget k D.q U (D.incoming G true) ≤ D.ceiling r := by
  let P := D.incoming G true
  have hc := (card_le_card (D.incoming_span G hg)).trans (CoverBox.card _ _)
  have he : (P.card : ℝ) ≤ (((2*D.span r+1)^4 : ℕ) : ℝ) := by exact_mod_cast hc
  refine (D.q.upper (2*k+1) 7 P _).trans ?_
  refine (sum_le_sum (s := P) fun x _ => density_le U k x).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

def fraction (r : ℕ) :=
  min (1-retention k r) (D.localRate * D.cutoff^3 / D.ceiling r)

theorem fraction_bounds (r : ℕ) : 0 < D.fraction r ∧ D.fraction r < 1 := by
  have hp := D.localRate_pos
  have hd := D.cutoff_pos
  have hc := D.ceiling_pos r
  obtain ⟨ha,hb⟩ := retention_bounds k r
  unfold fraction
  exact ⟨lt_min (sub_pos.mpr hb) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (sub_lt_self _ ha)⟩

/-- No hypothesis on the incoming field. The positive fraction is
chosen before the volume, the ordered priorities and both fields. -/
theorem contraction (hn : ∀ i, 2*D.m < dilate k n i)
    (rank : Box (dilate k n) ↪ ℕ) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0)
    {z : Box n} (hr : ∀ i, 2*r+1 < n i) (hg : G ⊆ box r z) :
    budget k D.q V G ≤ (1-D.fraction r) * budget k D.q U (D.incoming G true) +
      discrepancyCost k * patchNoise k n (D.replaced rank A U) V G := by
  let P := D.incoming G true
  by_cases hu : ∀ x ∈ P, ∀ i j, front U x i j ≤ D.cutoff
  · have hm : D.fraction r ≤ 1 - retention k r := min_le_left _ _
    exact (D.regular_gain G hn rank A U V hp hu hr hg).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hm]) (budget_nn _ _ _ _)) le_rfl)
  push Not at hu
  obtain ⟨x,hx,i,j,hij⟩ := hu
  have hc : 1 ≤ (peaks U P D.cutoff).card :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,i,j,hij.le⟩⟩
  have hf : D.cutoff^3 ≤ faces U P 3 := by
    refine le_trans ?_ (peak_count P U D.cutoff_pos.le 3)
    exact le_mul_of_one_le_right (pow_nonneg D.cutoff_pos.le _) (by exact_mod_cast hc)
  have he : D.fraction r * budget k D.q U P ≤ D.recovered P G U := by
    refine (mul_le_mul_of_nonneg_left (D.bounded G U hg) (D.fraction_bounds r).1.le).trans ?_
    have hl := (le_div_iff₀ (D.ceiling_pos r)).mp
      (show D.fraction r ≤ D.localRate * D.cutoff^3 / D.ceiling r from min_le_right _ _)
    exact hl.trans ((mul_le_mul_of_nonneg_left hf D.localRate_pos.le).trans
      (D.recovered_ge P G U))
  have hd : noisePrice k ≤ discrepancyCost k := by unfold noisePrice discrepancyCost; linarith
  have hh := D.repair_flux P G hn rank A U V hp
  have hflux : D.flux P G true U = D.recovered P G U := by
    change D.recovered P G U - faces U (P \ P) 2 = _
    simp [faces]
  rw [hflux] at hh
  change _ ≤ (1-D.fraction r) * budget k D.q U P + _
  linarith only [he,hh,mul_le_mul_of_nonneg_right hd (noise_nn V G (D.replaced rank A U))]

/-- A bounded output earns a strictly positive multiple of its own
squared curvature. The input coefficient is still exactly one. -/
theorem output_gain (hn : ∀ i, 2*D.m < dilate k n i)
    (rank : Box (dilate k n) ↪ ℕ) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0)
    {z : Box n} (hr : ∀ i, 2*r+1 < n i) (hg : G ⊆ box r z) :
    budget k D.q V G + D.fraction r * (ratio D.q * faces V G 2) ≤
      budget k D.q U (D.incoming G true) +
        2*discrepancyCost k * patchNoise k n (D.replaced rank A U) V G := by
  let N := patchNoise k n (D.replaced rank A U) V G
  let P := D.incoming G true
  have hh := D.contraction G hn rank A U V hp hr hg
  have hn' : 0 ≤ discrepancyCost k * N := mul_nonneg
    (by unfold discrepancyCost; linarith only [local_pos k]) (noise_nn _ _ _)
  have he : ratio D.q * faces V G 2 ≤ budget k D.q U P + discrepancyCost k * N :=
    (budget_lower D.q V G D.base_le k).trans (hh.trans
      (add_le_add (mul_le_of_le_one_left (budget_nn _ _ _ _)
        (sub_le_self _ (D.fraction_bounds r).1.le)) le_rfl))
  change _ ≤ budget k D.q U P + 2 * discrepancyCost k * N
  change _ ≤ (1 - D.fraction r) * budget k D.q U P + discrepancyCost k * N at hh
  linarith only [hh,mul_le_mul_of_nonneg_left he (D.fraction_bounds r).1.le,
    mul_le_of_le_one_left hn' (D.fraction_bounds r).2.le]

/-- The selected components need to fit in boxes. All the other
components can have arbitrary shape and size. The input footprints
are separated at the largest packing distance including both collars. -/
theorem simultaneous {ι : Type*} (T J : Finset ι) (G : ι → Finset (Box n))
    (hj : J ⊆ T) (hn : ∀ i, 2*D.m < dilate k n i)
    (rank : Box (dilate k n) ↪ ℕ) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0)
    (hr : ∀ i, 2*r+1 < n i) (hg : ∀ i ∈ J, ∃ z, G i ⊆ box r z)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      ∀ x ∈ D.incoming (G i) true, ∀ y ∈ D.incoming (G j) true,
        y ∉ box (7 + (2*k+1)^D.q.h + 7) x) :
    budget k D.q V (T.biUnion G) +
      (D.fraction r * ratio D.q) * ∑ i ∈ J, faces V (G i) 2 ≤
      budget k D.q U (T.biUnion (fun i => D.incoming (G i) true)) +
        2*discrepancyCost k * ∑ i ∈ T, patchNoise k n (D.replaced rank A U) V (G i) := by
  let P := fun i => D.incoming (G i) true
  let W := D.replaced rank A U
  let a := fun i => D.fraction r * ratio D.q * faces V (G i) 2
  have hh (i) (hi : i ∈ T) :
      budget k D.q V (G i) + (if i ∈ J then a i else 0) ≤
        budget k D.q U (P i) + 2*discrepancyCost k * patchNoise k n W V (G i) := by
    by_cases h : i ∈ J
    · obtain ⟨z,hz⟩ := hg i h
      rw [ite_eq_left h,show a i = D.fraction r * (ratio D.q * faces V (G i) 2) from mul_assoc _ _ _]
      exact D.output_gain (G i) hn rank A U V hp hr hz
    · rw [ite_eq_right h,add_zero]
      have he := D.repair_flux (P i) (G i) hn rank A U V hp
      have hv : 0 ≤ D.flux (P i) (G i) true U := by
        have h1 := mul_nonneg (half_pos D.coefficient_pos).le
          (faces_nn U (D.near (G i)) 3)
        have h2 := mul_nonneg (div_nonneg (ratio_pos D.base_pos).le (by norm_num : (0:ℝ) ≤ 4))
          (faces_nn U (P i \ D.near (G i)) 2)
        change 0 ≤ D.recovered (P i) (G i) U - faces U (P i \ P i) 2
        rw [show faces U (P i \ P i) 2 = 0 by simp [faces],sub_zero]
        exact add_nonneg h1 h2
      have hl : noisePrice k ≤ 2*discrepancyCost k := by
        unfold noisePrice discrepancyCost
        linarith only [local_pos k]
      exact (le_add_of_nonneg_right hv).trans (he.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl (noise_nn _ _ _))))
  have hm := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    show T.filter (· ∈ J) = J by ext; simp; exact fun h => hj h] at hm
  have hv := D.q.reserve_sum (2*k+1) 7 (density_nn k V) G T
  have he := D.q.reserve_far_sum (2*k+1) 7 (by omega) (density_nn k U) P T hsep
  unfold budget at *
  rw [he,mul_sum]
  exact (add_le_add hv le_rfl).trans hm

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.Scheme
