import Mettapedia.QuantumTheory.YangMills.RepairRadialPrice

/-!
# Local decrease of radial costs under quiet-shell repair

The estimate compares the reserve just before and just after the
deterministic replacement on a positive branch. Only representatives
that could modify a square in the target set are charged.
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
open Mettapedia.ProbabilityTheory.FiniteWitnesses (sum_biUnion_le_of_nonneg)

variable {k : ℕ} {n : Axis → ℕ} [∀ i, NeZero (n i)]
    {U W : Field (Box n) SU2} {Z I H P S : Finset (Box n)} {x z : Box n}
    {f : RadialCost} (hf : 0 < f.val 1)

include hf

theorem lower_square (k : ℕ) {q : Budget} (hq : q.base ≤ 1) (U : Field (Box n) SU2)
    (I : Finset (Box n)) :
    ratio q * faces U I 2 / 2 ≤ q.reserve (2*k+1) 7 I (site f k U) := by
  apply le_of_mul_le_mul_left _ hf
  have he : f.val 1 * faces U I 2 / 2 ≤ Radial.faceSum f.val U I := by
    simp only [faces,Radial.faceSum,mul_sum,sum_div]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
    linarith only [(sandwich f (front_nn U x i j) (front_le U x i j)).1]
  have hi := lower hf k U I q hq
  unfold price at hi
  linarith only [hi,mul_le_mul_of_nonneg_left he
    (show 0 ≤ ratio q from div_nonneg q.nonneg (by norm_num))]

theorem strong {q : Budget} {t : ℝ} (ht : 0 ≤ t) (ht' : 32 * 15^4 * t < q.base)
    (he : q.reserve (2*k+1) 7 H (site f k W) = q.expense (2*k+1) 7 H (site f k W) Z)
    (hz : z ∈ Z) : ∃ x ∈ box 7 z, ∃ i j, t ≤ front W x i j := by
  have hh := q.supported (2*k+1) 7 (site_nn f k W) he hz
  replace hh := hh.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun x _ _ => site_nn _ _ _ x))
  by_contra! h
  have hu := sum_le_sum (s := box 7 z) fun x hx =>
    small_site hf k W (x := x) (u := t) (fun i j => (h x hx i j).le)
  rw [sum_const,nsmul_eq_mul] at hu
  have hc : ((box 7 z).card : ℝ) ≤ 15^4 := by exact_mod_cast CoverBox.card 7 z
  have hi := mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) ht)
  exact ht'.not_ge (hh.trans (hu.trans (hi.trans_eq (by ring))))

theorem exposed {q : Budget} (hq : 8*q.base ≤ (Radial.radius k)^2)
    (he : q.reserve (2*k+1) 7 H (site f k W) = q.expense (2*k+1) 7 H (site f k W) Z)
    (hx : x ∈ CoverBox.outside 7 H Z) (i j : Axis) : front W x i j ≤ Radial.radius k := by
  have hh := q.exposed (2*k+1) 7 H (site f k W) (site_nn _ _ _) he hx
  apply le_of_sq_le_sq _ (Radial.radius_pos _).le
  linarith only [hh,hq,lower_site hf k W x i j]

variable {D : Scheme k} {A : Box n → Bool} {choice : Test.Draw n}

theorem changed (hp : D.T.prob U A ≠ 0) (hn : ∀ i, 2*D.m < n i)
    (hc : S ⊆ D.T.chosen (Test.priority choice) A) :
    (∑ x ∈ S.biUnion (box (D.R+16)), site f k (D.replaced choice A U) x) ≤
      #S * (Scheme.linearFill D.m * D.T.ε) := by
  let W := D.replaced choice A U
  refine (sum_biUnion_le_of_nonneg S (box (D.R+16)) _ (site_nn f k W)).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun o ho => ?_
  have hh := D.collar
  have he := Test.assembled_control hp (hc ho) D.fill (by omega) D.separate hn choice.2
  have h₁ := sum_le_sum (s := box (D.R+16) o) fun x hx =>
    small_site hf k W (x := x) (small_front he (by omega) hx)
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ : ((box (D.R+16) o).card : ℝ) ≤ (2*(D.m:ℝ)+1)^4 := by
    exact_mod_cast (card_le_card (CoverBox.mono (by omega : D.R+16 ≤ D.m) o)).trans
      (CoverBox.card D.m o)
  have ht : 0 ≤ treeCost D.m := by unfold treeCost shellCost; positivity
  have hε := D.T.pos
  unfold Scheme.linearFill
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (mul_nonneg ht hε.le)]

theorem witness (hD : D.Prepared) (hp : D.T.prob U A ≠ 0)
    (he : D.q.reserve (2*k+1) 7 H (site f k W) = D.q.expense (2*k+1) 7 H (site f k W) Z)
    (hW : W = D.replaced choice A U)
    (hH : box D.l z ⊆ H) (hz : z ∈ Z) (hc : z ∉ crowded D.l Z)
    (hfar : z ∉ (D.T.chosen (Test.priority choice) A).biUnion (box D.l)) :
    z ∈ (peaks W (CoverBox.outside 7 H Z) (D.T.ε/2)).biUnion (box D.l) := by
  obtain ⟨x,hx,i,j,hij⟩ := strong hf D.T.θ_pos.le hD.paid he hz
  have hl := D.crowd
  have hinner := D.inner
  have hg (y : Box n) (hy : y ∈ box (7+D.T.outer+2) z) (a b : Axis) :
      front W y a b = front U y a b := by
    rw [hW]
    exact front_off (R := D.R) a b (far_boxes (by omega) hy hfar)
  have he' := hg x (CoverBox.mono (by omega) _ hx) i j
  have hp' : D.T.θ ≤ peak U x := (hij.trans_eq he').trans
    (curve_le_peak U x (i,false) (j,false))
  rcases Test.repair_dichotomy (Test.priority choice) hp hp' with ⟨y,hy,hy'⟩|⟨w,hw,hw'⟩
  · have := D.T.wide
    exact (hfar (mem_biUnion.mpr ⟨y,hy,near_symmetric (by omega) hx hy'⟩)).elim
  obtain ⟨hwo,hwi⟩ := mem_sdiff.mp hw
  obtain ⟨y,hy,a,b,hy'⟩ := positive_peak U w
  have hzy := CoverBox.add (CoverBox.add hx hwo) hy
  have hfree := far_center (by omega) hz hc hx hzy (CoverBox.symm hy) hinner hwi
  replace hfree : y ∈ CoverBox.outside 7 H Z := CoverBox.mem_outside.mpr
    ⟨hH (CoverBox.mono (by omega) z hzy),(CoverBox.mem_outside.mp hfree).2⟩
  rw [hy',← hg y hzy] at hw'
  exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hfree,a,b,hw'.le⟩,
    CoverBox.mono (by omega) _ (CoverBox.symm hzy)⟩

/-- All representatives are used to predict. Only those in S enter the
saving, with a radius-two witness in the enlarged input window P. -/
theorem reduction (hD : D.Prepared) (hp : D.T.prob U A ≠ 0) (hn : ∀ i, 2*D.m < n i)
    (hH : H ⊆ P) (hs : S.biUnion (box 2) ⊆ P) (hc : S ⊆ D.T.chosen (Test.priority choice) A)
    (hnear : ∀ x ∈ H, ∀ o ∈ D.T.chosen (Test.priority choice) A, o ∈ box (D.R+2) x → o ∈ S) :
    price f k D.q (D.replaced choice A U) H + f.val 1 * (D.T.payment D.q/2 * #S) ≤
      price f k D.q U P := by
  let W := D.replaced choice A U
  let B := H \ S.biUnion (box (D.R+16))
  let J := S.biUnion (box 2)
  have hsep : ∀ x ∈ B, ∀ y ∈ J, y ∉ box (7+7) x :=
    fun _ hx _ hy => apart_boxes (show 2+(7+7) ≤ D.R+16 by omega) (mem_sdiff.mp hx).2 hy
  have he (x) (hx : x ∈ B) (i j : Axis) : front W x i j = front U x i j := by
    apply front_off
    intro hh
    obtain ⟨o,ht,hxo⟩ := mem_biUnion.mp hh
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨o,hnear x (mem_sdiff.mp hx).1 o ht (CoverBox.symm hxo),CoverBox.mono (by omega) _ hxo⟩)
  have hg (x) (hx : x ∈ B) : site f k W x = site f k U x := by
    simp only [site,he x hx]
  have hi : H \ B ⊆ S.biUnion (box (D.R+16)) := by
    intro x hx
    by_contra ht
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,ht⟩)
  have hu := D.q.extend (2*k+1) 7 (H := H) (site_nn f k W) hg
  have hl := D.q.separated (2*k+1) 7 (site_nn f k U) (sdiff_subset.trans hH) hs hsep
  have hh := lower_square hf k D.base_le U J
  have ht := (sum_le_sum_of_subset_of_nonneg hi (fun x _ _ => site_nn f k W x)).trans
    ((changed hf hp hn hc).trans (mul_le_mul_of_nonneg_left hD.fill (Nat.cast_nonneg _)))
  have hb := mul_le_mul_of_nonneg_left (triggered_on D.T hp hc) (ratio_pos D.base_pos).le
  rw [price,price,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hf.le
  dsimp only [W,J,Test.payment] at hu hl hh ht hb ⊢
  linarith only [hu,hl,hh,ht,hb]

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover
