import Mettapedia.QuantumTheory.YangMills.CenteredTileEnergy
import Mettapedia.Combinatorics.PolymerGas.CoverReserve

/-!
# Nonlinear curvature on arbitrary centered Wilson configurations

Minimize over boxes of radius seven. Costs count separated subsets
at several scales. Each projected box can be displaced by one site,
so a maximal separated subfamily suffices. The resulting estimate
retains a cubic term outside the boxes on both grids, as well as a
saving for the mergers and the crowded centers on the fine grid.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion Classical BigOperators

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas.CoverBox (box)
open Mettapedia.Combinatorics.PolymerGas.CoverBox
open Mettapedia.Combinatorics.PolymerGas.CoverBox.Packing

variable {k l : ℕ} {n : Axis → ℕ} [∀ i, NeZero (n i)]

def budget (k : ℕ) (q : Budget) (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  q.reserve (2*k+1) 7 H (density k V)

def noisePrice (k : ℕ) := 16 * (localFactor k + 1280)

theorem price_pos (k : ℕ) : 0 < noisePrice k := by
  have := local_pos k
  unfold noisePrice
  positivity

theorem anchor_cell (k : ℕ) (x : Box n) :
    cell (b := 2*k+1) (n := n) 0 (anchor k n x) = x := by
  funext i
  have h (z : ℤ) : scale (2*k+1) (n i) z =
      ((2*k+1 : ℕ) : ZMod ((2*k+1)*n i)) * z := by simp [scale]
  have hc : scale (2*k+1) (n i) (x i) =
      (((2*k+1:ℕ) * ((x i).val:ℤ) : ℤ) : ZMod ((2*k+1)*n i)) := by
    simpa using h (x i).val
  simp only [cell,anchor,Pi.zero_apply,add_zero,hc,cellCoord_cast]
  have hp : (0 : ℤ) < (2*k+1 : ℕ) := by positivity
  rw [Int.mul_ediv_cancel_left _ hp.ne']
  simp

def ratio (q : Budget) := q.base / (64*15^4)

theorem ratio_pos {q : Budget} (hq : 0 < q.base) : 0 < ratio q :=
  div_pos hq (by norm_num)

variable (q p : Budget) (V : Field (Box n) SU2) (H : Finset (Box n))

theorem budget_upper (k : ℕ) : budget k q V H ≤ faces V H 2 :=
  (q.upper _ _ _ _).trans (energy_sandwich V H k).2

theorem budget_lower (hq : q.base ≤ 1) (k : ℕ) :
    ratio q * faces V H 2 ≤ budget k q V H := by
  let v (x) := ∑ i, ∑ j, (front V x i j)^2
  have hnf : 0 ≤ ratio q := div_nonneg q.nonneg (by norm_num)
  have hv (x) : 0 ≤ v x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hb (x) : v x ≤ 64 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      pow_le_pow_left₀ (front_nn V x i j) (front_le _ _ _ _) 2) ?_
    norm_num [Axis]
  rw [faces,reorder,mul_sum]
  refine q.dual (2*k+1) 7 H (density k V) (w := fun x => ratio q * v x)
    (fun x => mul_nonneg hnf (hv x)) ?_ ?_
  · intro x _
    have he := (energy_sandwich V {x} k).1
    rw [faces,reorder,sum_singleton,energy,sum_singleton] at he
    change v x / 2 ≤ _ at he
    refine le_trans ?_ he
    have hr : ratio q ≤ 1/2 := by unfold ratio; linarith
    linarith only [mul_le_mul_of_nonneg_right hr (hv x)]
  · intro y
    have hn : ((H ∩ box 7 y).card:ℝ) ≤ 15^4 := by
      exact_mod_cast (card_le_card inter_subset_right).trans (card 7 y)
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) hnf).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hn (by positivity)) ?_
    unfold ratio
    linarith

theorem budget_nn (k : ℕ) : 0 ≤ budget k q V H :=
  q.dual (2*k+1) 7 H (density k V) (w := fun _ => 0) (fun _ => le_rfl)
    (fun x _ => density_nn _ _ _) (fun _ => by simpa using q.nonneg) |>.trans' (by simp)

variable (U : Field (Box (dilate k n)) SU2) (P : Finset (Box (dilate k n)))

theorem covered (hk : 1 ≤ k)
    (hq : 4*q.base ≤ (radius k)^2) (hp : p.Follows q) (hl : 2*l ≤ (2*k+1)^q.h)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P)
    {Z : Finset (Box (dilate k n))}
    (hz : budget k q U P = q.expense (2*k+1) 7 P (density k U) Z) :
    ∃ Y ⊆ Z.image (cell (b := 2*k+1) (n := n) 0), Apart 1 Y ∧
      (∀ x ∈ outside 7 H Y, box (patchRadius k) (anchor k n x) ⊆ outside 7 P Z) ∧
      budget k p V H + (faces U (outside 7 P Z) 3 + faces V (outside 7 H Y) 3) +
        q.refund p (2*k+1) l Z Y ≤ budget k q U P + noisePrice k * patchNoise k n U V H := by
  refine q.transfer p (2*k+1) 7 H (density k V) hp hl
    (by unfold patchRadius; omega : 7 + patchRadius k ≤ (2*k+1)*(7-1)) (by norm_num)
    0 (anchor k n) (anchor_cell k) (density_nn k U) hin (fun A B => faces U A 3 + faces V B 3)
    _ ?_ hz
  intro A _ B hb hi hu
  have hh : ∀ y ∈ A, ∀ i j, front U y i j ≤ radius k := by
    intro y hy i j
    refine (sq_le_sq₀ (front_nn _ _ _ _) (radius_pos k).le).mp ?_
    linarith only [lower U k y i j,hu y hy,hq]
  have he := descent U V hk hi hh
  have ha := mul_le_mul_of_nonneg_left ((toll_mono U V hb).trans (multiplicity U V H))
    (show 0 ≤ localFactor k + 1280 by have := local_pos k; positivity)
  change energy k V B + _ ≤ energy k U A + noisePrice k * patchNoise k n U V H
  unfold noisePrice
  linarith only [he,ha]


/-- Any optimal input cover can be used. Maximize the proved saving
over that finite set, avoiding a choice of centers in later integration. -/
def saving (k l : ℕ) (q : Budget) (V : Field (Box n) SU2) (H : Finset (Box n)) :=
  univ.sup' univ_nonempty fun Z =>
    if budget k q V H = q.expense (2*k+1) 7 H (density k V) Z then
      faces V (outside 7 H Z) 3 + q.unit/2 * (crowded l Z).card
    else 0

theorem saving_ge {Z : Finset (Box n)}
    (hz : budget k q V H = q.expense (2*k+1) 7 H (density k V) Z) :
    faces V (outside 7 H Z) 3 + q.unit/2 * (crowded l Z).card ≤ saving k l q V H := by
  unfold saving
  refine le_trans ?_ (le_sup' _ (mem_univ Z))
  rw [ite_eq_left hz]

theorem saving_nn (k l : ℕ) : 0 ≤ saving k l q V H := by
  obtain ⟨Z,hz⟩ := q.optimal (2*k+1) 7 H (density k V)
  exact (add_nonneg (faces_nn _ _ 3) (mul_nonneg (div_nonneg q.unit_nonneg (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _))).trans
      (saving_ge q V H hz)

theorem budget_step (hk : 1 ≤ k)
    (hq : 4*q.base ≤ (radius k)^2) (hp : p.Follows q) (hl : 2*l ≤ (2*k+1)^q.h)
    (hin : ∀ x ∈ H, box (patchRadius k) (anchor k n x) ⊆ P) :
    budget k p V H + saving k l q U P ≤ budget k q U P + noisePrice k * patchNoise k n U V H := by
  have he (Z) (hz : budget k q U P = q.expense (2*k+1) 7 P (density k U) Z) :
      budget k p V H + (faces U (outside 7 P Z) 3 + q.unit/2*(crowded l Z).card) ≤
        budget k q U P + noisePrice k * patchNoise k n U V H := by
    obtain ⟨Y,hy,_,_,hh⟩ := covered q p V H U P hk hq hp hl hin hz
    linarith only [hh,q.refund_lower p _ hp hy l,faces_nn V (outside 7 H Y) 3]
  rw [add_comm,← le_sub_iff_add_le,saving]
  refine sup'_le _ _ fun Z _ => ?_
  split
  · next hz => linarith only [he Z hz]
  · obtain ⟨W,hw⟩ := q.optimal (2*k+1) 7 P (density k U)
    have hn := mul_nonneg (div_nonneg q.unit_nonneg (by norm_num : (0:ℝ) ≤ 2))
      (Nat.cast_nonneg (α := ℝ) (crowded l W).card)
    linarith only [he W hw,hn,faces_nn U (outside 7 P W) 3]

end Mettapedia.QuantumTheory.YangMills.CenteredTileBound.Exchange
