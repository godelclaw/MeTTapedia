import Mettapedia.QuantumTheory.YangMills.RepairRadialProjection

/-!
# Counting the centers needed in a radial comparison

A center with a full testing neighborhood has a nearby repair, is
crowded, or produces a distinct kind of witness on the exposed set.
All three alternatives pay out of actual terms in the comparison.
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

variable {k : ℕ} {n : Axis → ℕ} {D : Scheme k} {g : RadialCost}
    {U W : Field (Box n) SU2} {Z I H S : Finset (Box n)}
    {A : Box n → Bool}

def volume (D : Scheme k) := (2*((D.l:ℝ)+7)+1)^4

theorem volume_ge (D : Scheme k) : 1 ≤ volume D :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) D.l])

def witnesses (D : Scheme k) (W : Field (Box n) SU2) (H Z S : Finset (Box n)) :=
  S ∪ crowded D.l Z ∪ peaks W (CoverBox.outside 7 H Z) (D.T.ε/2)

def population (D : Scheme k) (W : Field (Box n) SU2) (H Z S : Finset (Box n)) :=
  (#S:ℝ) + #(crowded D.l Z) + #(peaks W (CoverBox.outside 7 H Z) (D.T.ε/2)) +
    ((#Z:ℝ) - #(interior D.l H Z))

theorem population_ge (D : Scheme k) (W : Field (Box n) SU2) (H Z S : Finset (Box n)) :
    (#(witnesses D W H Z S):ℝ) + ((#Z:ℝ) - #(interior D.l H Z)) ≤ population D W H Z S := by
  refine add_le_add ?_ le_rfl
  exact_mod_cast (card_union_le (S ∪ crowded D.l Z)
    (peaks W (CoverBox.outside 7 H Z) (D.T.ε/2))).trans
      (Nat.add_le_add_right (card_union_le S _) _)

theorem covered_by (D : Scheme k) (W : Field (Box n) SU2) (H Z S : Finset (Box n)) :
    (#((witnesses D W H Z S).biUnion (box (D.l+7))):ℝ) +
      ((#Z:ℝ) - #(interior D.l H Z)) ≤ volume D * population D W H Z S := by
  let B := witnesses D W H Z S
  have hc : (#(B.biUnion (box (D.l+7))):ℝ) ≤ (#B:ℝ) * volume D := by
    unfold volume
    exact_mod_cast covered_card (D.l+7) B
  have hh : (#(interior D.l H Z):ℝ) ≤ #Z := by exact_mod_cast card_le_card (interior_le D.l H Z)
  have he := mul_le_mul_of_nonneg_left (population_ge D W H Z S) (zero_le_one.trans (volume_ge D))
  dsimp only [B] at hc
  linarith only [hc,he,mul_le_mul_of_nonneg_right (volume_ge D) (sub_nonneg.mpr hh)]

variable [∀ i, NeZero (n i)] {choice : Test.Draw n}
    (hD : D.Prepared) (hg : 0 < g.val 1) (hp : D.T.prob U A ≠ 0)
    (he : D.q.reserve (2*k+1) 7 H (site g k W) = D.q.expense (2*k+1) 7 H (site g k W) Z)
    (hW : W = D.replaced choice A U)
    (hnear : ∀ x ∈ H, ∀ o ∈ D.T.chosen (Test.priority choice) A, o ∈ box (D.R+2) x → o ∈ S)

include hD hg hp he hW hnear in
theorem center_witness :
    interior D.l H Z ⊆ (witnesses D W H Z S).biUnion (box D.l) := by
  intro z hz
  obtain ⟨hz',hh⟩ := mem_filter.mp hz
  by_cases hc : z ∈ crowded D.l Z
  · exact mem_biUnion.mpr ⟨z,mem_union_left _ (mem_union_right _ hc),CoverBox.center _ _⟩
  by_cases hf : z ∈ (D.T.chosen (Test.priority choice) A).biUnion (box D.l)
  · obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hf
    have hyh := hh (CoverBox.symm hy')
    have hys := hnear y hyh y hy (CoverBox.center _ _)
    exact mem_biUnion.mpr ⟨y,mem_union_left _ (mem_union_left _ hys),hy'⟩
  obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp (witness hg hD hp he hW hh hz' hc hf)
  exact mem_biUnion.mpr ⟨y,mem_union_right _ hy,hy'⟩

omit [∀ i, NeZero (n i)] in
theorem count (hi : interior D.l H Z ⊆ (witnesses D W H Z S).biUnion (box D.l)) :
    (#Z:ℝ) ≤ volume D * population D W H Z S := by
  have hs : interior D.l H Z ⊆ (witnesses D W H Z S).biUnion (box (D.l+7)) := by
    refine hi.trans ?_
    intro z hz
    obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hz
    exact mem_biUnion.mpr ⟨y,hy,CoverBox.mono (by omega) _ hy'⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  linarith only [hh,covered_by D W H Z S]

include hW hnear in
theorem preserved (hi : interior D.l H Z ⊆ (witnesses D W H Z S).biUnion (box D.l))
    (hI : ∀ x ∈ I, box (D.l+7) x ⊆ H)
    {x : Box n} (hx : x ∈ I) (ho : x ∉ (witnesses D W H Z S).biUnion (box (D.l+7))) :
    x ∈ CoverBox.outside 7 H Z ∧ ∀ i j, front U x i j = front W x i j := by
  have hxh := hI x hx (CoverBox.center _ _)
  constructor
  · refine CoverBox.mem_outside.mpr ⟨hxh,?_⟩
    intro z hz
    refine fun (hzx : x ∈ box 7 z) => ?_
    have hxz := @CoverBox.symm 4 n 7 z x hzx
    have hh : box D.l z ⊆ H := by
      intro y hy
      have hyx := CoverBox.add hxz hy
      rw [Nat.add_comm] at hyx
      exact hI x hx hyx
    exact far_boxes (a := 7) (b := D.l) (d := D.l+7) (by omega) hxz ho
      (hi (mem_filter.mpr ⟨hz,hh⟩))
  · intro i j
    rw [hW]
    symm
    apply front_off
    intro hv
    obtain ⟨o,hc,hxo⟩ := mem_biUnion.mp hv
    have hos := hnear x hxh o hc (CoverBox.symm hxo)
    have hl := D.crowd
    exact ho (mem_biUnion.mpr ⟨o,mem_union_left _ (mem_union_left _ hos),
      CoverBox.mono (by omega) _ hxo⟩)

omit [∀ i, NeZero (n i)] in
theorem spill {a : ℝ → ℝ} (ha : ∀ {u}, 0 ≤ u → 0 ≤ a u)
    (hb : ∀ {u}, 0 ≤ u → u ≤ 2 → a u ≤ 12 * g.val 1)
    (h : ∀ x ∈ I, x ∉ (witnesses D W H Z S).biUnion (box (D.l+7)) →
      x ∈ CoverBox.outside 7 H Z ∧ ∀ i j, front U x i j = front W x i j) :
    Radial.faceSum a U I ≤ Radial.faceSum a W (CoverBox.outside 7 H Z) +
      192 * g.val 1 * volume D * population D W H Z S := by
  let v (X : Field (Box n) SU2) (x) := ∑ i, ∑ j, a (front X x i j)
  have hn (X : Field (Box n) SU2) (x) : 0 ≤ v X x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => ha (front_nn _ _ _ _)
  have hm (x) : v U x ≤ 192 * g.val 1 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      hb (front_nn U x i j) (front_le U x i j)) ?_
    simp [Axis]
    linarith
  let A := (witnesses D W H Z S).biUnion (box (D.l+7))
  have hs : I \ A ⊆ CoverBox.outside 7 H Z := fun x hx =>
    (h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).1
  have hw : ∑ x ∈ I \ A, v U x = ∑ x ∈ I \ A, v W x :=
    sum_congr rfl fun x hx => by
      simp only [v,(h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).2]
  rw [Radial.faceSum,Radial.faceSum,reorder,reorder]
  change ∑ x ∈ I, v U x ≤ ∑ x ∈ CoverBox.outside 7 H Z, v W x + _
  have he : I \ A = I \ (I ∩ A) := by ext; simp
  rw [← sum_sdiff (show I ∩ A ⊆ I from inter_subset_left),← he,hw]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hn W x))
    ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => hn U x)).trans ?_)
  refine (sum_le_sum fun x _ => hm x).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (#A:ℝ) ≤ volume D * population D W H Z S :=
    (le_add_of_nonneg_right (sub_nonneg.mpr (Nat.cast_le.mpr
      (card_le_card (interior_le D.l H Z))))).trans (covered_by D W H Z S)
  linarith only [mul_le_mul_of_nonneg_left hc (g.nonneg zero_le_one)]

omit [∀ i, NeZero (n i)] in
theorem high_count {t : ℝ} (ht : 0 ≤ t) (W : Field (Box n) SU2) (I : Finset (Box n)) :
    g.val 1 * (t^3/2 * #(peaks W I t)) ≤ Radial.faceSum (Radial.higher g) W I := by
  have hh := mul_le_mul_of_nonneg_left (peak_count I W ht 3) (g.nonneg zero_le_one)
  refine le_trans (b := g.val 1 * faces W I 3 / 2) (by linarith only [hh]) ?_
  simp only [Radial.faceSum,faces,mul_sum,sum_div]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
  have hi := front_nn W x i j
  rw [Radial.higher]
  linarith only [mul_le_mul_of_nonneg_left (sandwich g hi (front_le W x i j)).1 hi]

def unitCost (D : Scheme k) :=
  min (min 1 (D.T.payment D.q/4)) (min (D.q.unit/4) ((D.T.ε/2)^3 / 2))

theorem unitCost_pos (D : Scheme k) : 0 < unitCost D := by
  have := D.T.payment_pos D.base_pos
  have := D.positive
  have := D.T.pos
  unfold unitCost
  positivity

omit [∀ i, NeZero (n i)] in
theorem pay_population (D : Scheme k) (W : Field (Box n) SU2) (H Z S : Finset (Box n)) :
    g.val 1 * (unitCost D * population D W H Z S) ≤
      g.val 1 * (D.T.payment D.q / 4 * #S + saved D H Z / 2) +
      Radial.faceSum (Radial.higher g) W (CoverBox.outside 7 H Z) := by
  have ha : unitCost D ≤ D.T.payment D.q/4 := (min_le_left _ _).trans (min_le_right _ _)
  have hb : unitCost D ≤ D.q.unit/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc : unitCost D ≤ (D.T.ε/2)^3/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hd : unitCost D ≤ D.q.base/4 := by linarith only [hb,D.q.small,D.positive]
  have hh : (#(interior D.l H Z):ℝ) ≤ #Z := by exact_mod_cast card_le_card (interior_le D.l H Z)
  have hi : unitCost D * population D W H Z S ≤
      D.T.payment D.q / 4 * #S + saved D H Z / 2 +
      ((D.T.ε/2)^3/2)* #(peaks W (CoverBox.outside 7 H Z) (D.T.ε/2)) := by
    unfold population saved
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) S.card),
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (crowded D.l Z).card),
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ)
        (peaks W (CoverBox.outside 7 H Z) (D.T.ε/2)).card),
      mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hh)]
  linarith only [mul_le_mul_of_nonneg_left hi (g.nonneg zero_le_one),
    high_count (g := g) (half_pos D.T.pos).le W (CoverBox.outside 7 H Z)]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover
