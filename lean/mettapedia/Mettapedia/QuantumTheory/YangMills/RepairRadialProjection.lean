import Mettapedia.QuantumTheory.YangMills.RepairRadialDrop

/-!
# Radial comparison across a moving window

Only centers with a full testing neighborhood in the input window
need to be projected. The other centers contribute a saving in the
cardinality part of the price. This prevents a loss of control at
the boundary of the window.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box crowded)
open CoverBox.Packing (Budget)
open Mettapedia.Analysis (RadialCost)

variable {k : ℕ} {n : Axis → ℕ} [∀ i, NeZero (n i)]

def interior (l : ℕ) (H Z : Finset (Box n)) := Z.filter fun z => box l z ⊆ H

omit [∀ i, NeZero (n i)] in
theorem interior_le (l : ℕ) (H Z : Finset (Box n)) : interior l H Z ⊆ Z := filter_subset _ _

variable {D : Scheme k} {H Z I : Finset (Box (dilate k n))} {G : Finset (Box n)}
    {W : Field (Box (dilate k n)) SU2} {f g : RadialCost} {r : ℝ}

/-- The radius seven boxes on the output still enclose all required
projections for this restricted net. -/
theorem projection (hI : ∀ x ∈ I, box (D.l+7) x ⊆ H)
    (hin : ∀ x ∈ G, box (patchRadius k) (anchor k n x) ⊆ I) (Z : Finset (Box (dilate k n))) :
    ∃ Y : Finset (Box n), Y ⊆ (interior D.l H Z).image (CoverBox.cell (b := 2*k+1) (n := n) 0) ∧
      CoverBox.Apart 1 Y ∧
      ∀ x ∈ CoverBox.outside 7 G Y, box (patchRadius k) (anchor k n x) ⊆ CoverBox.outside 7 H Z := by
  let a := (0 : CoverBox.Fine (2*k+1) n)
  obtain ⟨Y,hy,hw,hy'⟩ := CoverBox.maximal_net 1 ((interior D.l H Z).image (CoverBox.cell a))
  have hk := D.odd
  have he := CoverBox.project_outside a (anchor k n) (anchor_cell k)
    (by unfold patchRadius; omega : 7 + patchRadius k ≤ (2*k+1)*(7-1)) (by norm_num) hin hy'
  refine ⟨Y,hy,hw,fun x hx u hu => ?_⟩
  obtain ⟨hi,hg⟩ := CoverBox.mem_outside.mp (he x hx hu)
  refine CoverBox.mem_outside.mpr ⟨hI u hi (CoverBox.center _ _),fun z hz => ?_⟩
  intro h
  have hz' : box D.l z ⊆ H := by
    intro v hv
    have hh := @CoverBox.add 4 (dilate k n) 7 D.l u z v (@CoverBox.symm 4 (dilate k n) 7 z u h) hv
    rw [Nat.add_comm 7 D.l] at hh
    exact hI u hi hh
  have hm : z ∈ interior D.l H Z := mem_filter.mpr ⟨hz,hz'⟩
  exact hg z hm h

def saved (D : Scheme k) (H Z : Finset (Box n)) :=
  D.q.base/2 * ((Z.card:ℝ) - (interior D.l H Z).card) +
    D.q.unit/2 * (crowded D.l Z).card

omit [∀ i, NeZero (n i)] in
theorem saved_nn (D : Scheme k) (H Z : Finset (Box n)) : 0 ≤ saved D H Z := by
  have hc : ((interior D.l H Z).card:ℝ) ≤ Z.card := by
    exact_mod_cast card_le_card (interior_le D.l H Z)
  exact add_nonneg (mul_nonneg (half_pos D.base_pos).le (sub_nonneg.mpr hc))
    (mul_nonneg (half_pos D.positive).le (Nat.cast_nonneg _))

private theorem merge {Y : Finset (Box n)}
    (hy : Y ⊆ (interior D.l H Z).image (CoverBox.cell (b := 2*k+1) (n := n) 0))
    (hw : CoverBox.Apart 1 Y) :
    D.q.price (2*k+1) Y + saved D H Z ≤ D.q.price (2*k+1) Z := by
  have hh := D.q.merge (hy.trans (image_mono _ (interior_le D.l H Z))) hw D.deep
  have h₁ : (Y.card:ℝ) ≤ (interior D.l H Z).card := by
    exact_mod_cast (card_le_card hy).trans card_image_le
  have h₂ : ((interior D.l H Z).card:ℝ) ≤ Z.card := by
    exact_mod_cast card_le_card (interior_le D.l H Z)
  unfold saved
  linarith only [hh,mul_nonneg (sub_nonneg.mpr D.q.small) (sub_nonneg.mpr (h₁.trans h₂)),
    mul_le_mul_of_nonneg_left h₁ D.base_pos.le]

private theorem comparison {e : ℝ} (he : 0 ≤ e)
    (hg : 0 < g.val 1) (hr : 1/2 ≤ r)
    (h : f.val 1 ≤ (r + e)*g.val 1)
    {Y : Finset (Box n)}
    (hy : Y ⊆ (interior D.l H Z).image (CoverBox.cell (b := 2*k+1) (n := n) 0))
    (hw : CoverBox.Apart 1 Y) :
    f.val 1 * D.q.price (2*k+1) Y + g.val 1/2 * saved D H Z ≤
      r * (g.val 1 * D.q.price (2*k+1) Z) +
      g.val 1 * (2*e*D.q.base * Z.card) := by
  have hn := (mul_nonneg D.base_pos.le (Nat.cast_nonneg (α := ℝ) Y.card)).trans
    (D.q.bounds (2*k+1) Y).1
  have hm := merge hy hw
  have he' := mul_le_mul_of_nonneg_left (D.q.bounds (2*k+1) Z).2 (mul_nonneg he hg.le)
  have hl := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (show 0 ≤ r+e by linarith) hg.le)
  have hs := mul_le_mul_of_nonneg_right (show 1/2 ≤ r+e by linarith)
    (mul_nonneg hg.le (saved_nn D H Z))
  linarith only [mul_le_mul_of_nonneg_right h hn,he',hl,hs]

/-- Comparison at two different costs and any optimal cover of the
intermediate configuration. The last term is the exact allowance for
raising the output price above the desired geometric multiple. -/
theorem project (hD : D.Prepared) (hf : 0 < f.val 1) (hg : 0 < g.val 1)
    (T : f.Comparison g (area k) r) (hr : 1/2 ≤ r)
    (hcost : ∀ {x}, 0 ≤ x → f.val x ≤ 2*g.val x)
    {e : ℝ} (he : 0 ≤ e) (h : f.val 1 ≤ (r+e)*g.val 1)
    (hI : ∀ x ∈ I, box (D.l+7) x ⊆ H)
    (hin : ∀ x ∈ G, box (patchRadius k) (anchor k n x) ⊆ I)
    (hz : D.q.reserve (2*k+1) 7 H (site g k W) = D.q.expense (2*k+1) 7 H (site g k W) Z)
    (V : Field (Box n) SU2) :
    let E := CoverBox.outside 7 H Z
    price f k D.q V G + Radial.faceSum (Radial.higher g) W E +
        Radial.faceSum (Radial.surplus f g k r) W E / 2 + g.val 1/2 * saved D H Z ≤
      r * price g k D.q W H + 2 * Radial.majorant k * Radial.paid f k n W V G +
        g.val 1 * (2*e*D.q.base * Z.card) := by
  obtain ⟨Y,hy,hw,hi⟩ := projection hI hin Z
  have hh : 3 ≤ area k * r := by
    linarith only [mul_le_mul (area_large D.odd) hr (by norm_num) (area_pos _).le]
  have hb := Radial.descent W V D.odd T hh hcost hi
    (fun _ hx => exposed hg hD.cutoff hz hx)
  have hl := mul_le_mul_of_nonneg_left
    (D.q.reserve_le (2*k+1) 7 G (site f k V) Y) hf.le
  rw [CoverBox.Packing.Budget.expense,mul_add,recover hf] at hl
  have hm := Radial.paid_mono f W V (CoverBox.outside_subset (r := 7) G Y)
  have ha := comparison he hg hr h hy hw
  have hn : 0 ≤ Radial.majorant k := by linarith only [Radial.majorant_least k]
  have hs := Radial.faceSum_nn V (Radial.higher_nn f) (CoverBox.outside 7 G Y)
  dsimp only [price]
  rw [hz,CoverBox.Packing.Budget.expense,mul_add (g.val 1),recover hg]
  linarith only [hb,hl,ha,hs,mul_le_mul_of_nonneg_left hm hn]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover
