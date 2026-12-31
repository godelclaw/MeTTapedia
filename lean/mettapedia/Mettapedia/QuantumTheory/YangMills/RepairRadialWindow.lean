import Mettapedia.QuantumTheory.YangMills.RepairRadialStep

/-!
# Dissipation on the whole incoming window

A narrow comparison leaves out the remote sites. Separation prices
these sites even in the presence of the optimal cover of the narrow
window. Average this comparison with a wider one on the same draw.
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
open CenteredTileBound.Excess (Layer)

variable {k : ℕ} (D : Scheme k) {n : Axis → ℕ}

def rate := min (savingRate D/2) (ratio D.q/24)

theorem rate_pos : 0 < rate D := by
  have := saving_pos D
  have := ratio_pos D.base_pos
  unfold rate
  positivity

variable {f g : RadialCost} {r : ℝ}

private theorem tail (hr : r ≤ 1) (U : Field (Box n) SU2) (P : Finset (Box n)) :
    Radial.faceSum (charge f g k r) U P ≤ 3 * Radial.faceSum g.val U P := by
  simp only [Radial.faceSum,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
  have hu := front_nn U x i j
  have hn := g.nonneg hu
  have hh := div_nonneg (f.nonneg (mul_nonneg (area_pos k).le hu)) (sq_nonneg (area k))
  unfold charge Radial.higher Radial.surplus Radial.scaled
  linarith only [hh,mul_le_mul_of_nonneg_right (front_le U x i j) hn,
    mul_le_mul_of_nonneg_right hr hn]

private theorem recover_all (T : f.Comparison g (area k) r) (hr : r ≤ 1)
    (U : Field (Box n) SU2) (P J : Finset (Box n)) :
    rate D * Radial.faceSum (charge f g k r) U P ≤
      savingRate D/2 * Radial.faceSum (charge f g k r) U J +
        ratio D.q/8 * Radial.faceSum g.val U (P \ J) := by
  have hs : P ⊆ J ∪ (P \ J) := by
    intro x hx
    by_cases h : x ∈ J
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have he : Radial.faceSum (charge f g k r) U P ≤
      Radial.faceSum (charge f g k r) U J + Radial.faceSum (charge f g k r) U (P \ J) := by
    rw [Radial.faceSum,Radial.faceSum,Radial.faceSum,reorder,reorder,reorder]
    have hd : Disjoint J (P \ J) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => charge_nn T (front_nn _ _ _ _))
  refine (mul_le_mul_of_nonneg_left he (rate_pos D).le).trans ?_
  rw [mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (Radial.faceSum_nn U (charge_nn T) J))
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Radial.faceSum_nn U (charge_nn T) (P \ J))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (tail (k := k) (f := f) (g := g) hr U (P \ J))
    (ratio_pos D.base_pos).le]

def inner (G : Finset (Box n)) := D.guard (parents k G) G

def middle (G : Finset (Box n)) := (inner D G).biUnion (box 14)

def incoming (G : Finset (Box n)) := D.guard (middle D G) G

theorem parents_le (G : Finset (Box n)) : parents k G ⊆ middle D G := by
  intro x hx
  have hi : x ∈ inner D G :=
    mem_biUnion.mpr ⟨x,mem_union_right _ hx,CoverBox.center _ _⟩
  exact mem_biUnion.mpr ⟨x,hi,CoverBox.center _ _⟩

theorem nested (G : Finset (Box n)) : inner D G ⊆ incoming D G := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨y,(union_subset_union
    (biUnion_subset_biUnion_of_subset_left _ (parents_le D G)) (Subset.refl _)) hy,hxy⟩

variable {D} [∀ i, NeZero (n i)]

/-- Price every input site, including those outside the parent set.
Only the prescribed output errors occur on the right. -/
theorem window (hD : D.Prepared) (hf : 0 < f.val 1) (hg : 0 < g.val 1)
    (T : f.Comparison g (area k) r) (hr : 1/2 ≤ r) (hr' : r ≤ 1)
    (hcost : ∀ {x}, 0 ≤ x → f.val x ≤ 2*g.val x)
    (hs : f.val 1 ≤ (r + allowance D)*g.val 1)
    (G : Finset (Box n)) (hn : ∀ i, 2*D.m < dilate k n i)
    (choice : Test.Draw (dilate k n)) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0) :
    price f k D.q V G + rate D * Radial.faceSum (charge f g k r) U (incoming D G) ≤
      r * price g k D.q U (incoming D G) +
        2 * Radial.majorant k * Radial.paid f k n (D.replaced choice A U) V G := by
  let L := inner D G
  let J := middle D G
  let P := incoming D G
  have he : ∀ x ∈ L, ∀ y ∈ P \ J, y ∉ box (7+7) x :=
    fun x hx y hy h => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,h⟩)
  have hc : price g k D.q U L + price g k D.q U (P \ J)/2 ≤ price g k D.q U P := by
    have hh := D.q.separated (2*k+1) 7 (site_nn g k U) (nested D G) sdiff_subset he
    unfold price
    rw [mul_div_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left hh hg.le
  have hq := lower hg k U (P \ J) D.q D.base_le
  have ha := step hD hf hg T hr hr' hcost hs (parents k G) G (Subset.refl _) hn choice A U V hp
  have hb := step hD hf hg T hr hr' hcost hs J G (parents_le D G) hn choice A U V hp
  have hd := recover_all D T hr' U P J
  have hn' := mul_nonneg (saving_pos D).le (Radial.faceSum_nn U (charge_nn T) (parents k G))
  have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ r by linarith)
  have hl := mul_le_mul_of_nonneg_right hr
    ((mul_nonneg (ratio_pos D.base_pos).le (Radial.faceSum_nn U g.nonneg (P \ J))).trans hq)
  dsimp only [L,P,J,inner,incoming] at hd hm hl hq hb ⊢
  linarith only [ha,hb,hd,hm,hl,hn',hq]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover
