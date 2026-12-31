import Mettapedia.QuantumTheory.YangMills.RepairRadialCount

/-!
# A radial comparison on arbitrary Wilson fields

The two costs may change between layers. Normalization by the unit
chord gives one bound on the allowable relative growth across the
comparison. All constants are set before the volume, both fields,
the mask, the order of selection and the branch of positive weight.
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

variable {k : ℕ} (D : Scheme k) {n : Axis → ℕ}

def allowance := unitCost D / (4 * D.q.base * volume D)

def savingRate := unitCost D / (4 * (1 + 192 * volume D))

theorem allowance_pos : 0 < allowance D := by
  have := unitCost_pos D
  have := D.base_pos
  have := zero_lt_one.trans_le (volume_ge D)
  unfold allowance
  positivity

theorem saving_pos : 0 < savingRate D := by
  have := unitCost_pos D
  have := zero_lt_one.trans_le (volume_ge D)
  unfold savingRate
  positivity

private theorem saving_bounds :
    savingRate D ≤ 1/4 ∧ savingRate D * 192 * volume D ≤ unitCost D / 4 := by
  have h := unitCost_pos D
  have hv := zero_lt_one.trans_le (volume_ge D)
  have he : savingRate D * (4 * (1 + 192 * volume D)) = unitCost D :=
    div_mul_cancel₀ _ (by positivity)
  have hl : unitCost D ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hs := saving_pos D
  constructor <;> linarith only [he,hl,hs,mul_pos hs hv]

private theorem extra {a z m : ℝ} (ha : 0 ≤ a) (hc : z ≤ volume D * m) :
    a * (2 * allowance D * D.q.base * z) ≤ a * (unitCost D * m) / 2 := by
  have hv := zero_lt_one.trans_le (volume_ge D)
  have hh := D.base_pos
  have hn := mul_nonneg (allowance_pos D).le hh.le
  have he : allowance D * (4 * D.q.base * volume D) = unitCost D :=
    div_mul_cancel₀ _ (by positivity)
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg ha hn)]

private theorem pay {v u n h e p m a : ℝ}
    (hh : 0 ≤ h) (he : 0 ≤ e) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (h₁ : v + h + e/2 + p ≤ u + n + unitCost D * m / 2)
    (h₂ : unitCost D * m ≤ p + h)
    (h₃ : a ≤ h + e + 192 * volume D * m) :
    v + savingRate D * a ≤ u + n := by
  obtain ⟨hl,hr⟩ := saving_bounds D
  linarith only [h₁,h₂,hh,hp,he,mul_le_mul_of_nonneg_left h₃ (saving_pos D).le,
    mul_le_mul_of_nonneg_right hl (add_nonneg hh he),mul_le_mul_of_nonneg_right hr hm]

variable {f g : RadialCost} {r : ℝ}

def charge (f g : RadialCost) (k : ℕ) (r u : ℝ) :=
  Radial.higher g u + Radial.surplus f g k r u

theorem charge_nn (T : f.Comparison g (area k) r) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ charge f g k r u :=
  add_nonneg (Radial.higher_nn _ hu) (Radial.surplus_nn T hu)

theorem charge_le (hr : r ≤ 1) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 2) :
    charge f g k r u ≤ 12 * g.val 1 := by
  have hn := g.nonneg hu
  have hs := (sandwich g hu hv).2.trans
    (mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) (g.nonneg zero_le_one)))
  have hh := div_nonneg (f.nonneg (mul_nonneg (area_pos k).le hu)) (sq_nonneg (area k))
  unfold charge Radial.higher Radial.surplus Radial.scaled
  linarith only [hh,mul_le_mul_of_nonneg_right hv hn,mul_le_mul_of_nonneg_right hr hn,hs]

variable {D} [∀ i, NeZero (n i)]
    (hD : D.Prepared) (hf : 0 < f.val 1) (hg : 0 < g.val 1)
    (T : f.Comparison g (area k) r) (hr : 1/2 ≤ r) (hr' : r ≤ 1)
    (hcost : ∀ {x}, 0 ≤ x → f.val x ≤ 2*g.val x)
    (hs : f.val 1 ≤ (r + allowance D)*g.val 1)

include hD hf hg T hr hr' hcost hs

theorem compare {U W : Field (Box (dilate k n)) SU2} {V : Field (Box n) SU2}
    {I H P S : Finset (Box (dilate k n))} {G : Finset (Box n)}
    {A : Box (dilate k n) → Bool} {choice : Test.Draw (dilate k n)}
    (hn : ∀ i, 2*D.m < dilate k n i) (hp : D.T.prob U A ≠ 0)
    (hW : W = D.replaced choice A U) (hI : ∀ x ∈ I, box (D.l+7) x ⊆ H)
    (hin : ∀ x ∈ G, box (patchRadius k) (anchor k n x) ⊆ I)
    (hH : H ⊆ P) (hS : S.biUnion (box 2) ⊆ P) (hc : S ⊆ D.T.chosen (Test.priority choice) A)
    (hnear : ∀ x ∈ H, ∀ o ∈ D.T.chosen (Test.priority choice) A, o ∈ box (D.R+2) x → o ∈ S) :
    price f k D.q V G + savingRate D * Radial.faceSum (charge f g k r) U I ≤
      r * price g k D.q U P + 2 * Radial.majorant k * Radial.paid f k n W V G := by
  obtain ⟨Z,hz⟩ := D.q.optimal (2*k+1) 7 H (site g k W)
  let E := CoverBox.outside 7 H Z
  let m := g.val 1 * population D W H Z S
  let p := g.val 1 * (D.T.payment D.q/4 * #S + saved D H Z / 2)
  have h₀ := center_witness hD hg hp hz hW hnear
  have ha := count h₀
  have he := project hD hf hg T hr hcost (allowance_pos D).le hs hI hin hz V
  have hd := reduction hg hD hp hn hH hS hc hnear
  rw [← hW] at hd
  have hv := mul_le_mul_of_nonneg_left hd (show 0 ≤ r by linarith)
  have hb := spill (charge_nn T) (charge_le hr') (fun x => preserved hW hnear h₀ hI (x := x))
  have ht := D.T.payment_pos D.base_pos
  have hn' := saved_nn D H Z
  have hne := Radial.faceSum_nn W (Radial.surplus_nn T) E
  have hnh := Radial.faceSum_nn W (Radial.higher_nn g) E
  have hnp : 0 ≤ p := by unfold p; positivity
  have hnm : 0 ≤ m := by
    refine mul_nonneg hg.le (nonneg_of_mul_nonneg_right
      ((Nat.cast_nonneg _).trans ha) (zero_lt_one.trans_le (volume_ge D)))
  refine pay D hnh hne hnp hnm ?_ ?_ ?_
  · have hh := mul_le_mul_of_nonneg_right hr
      (mul_nonneg (mul_nonneg hg.le ht.le) (Nat.cast_nonneg (α := ℝ) S.card))
    dsimp only [E,p,m]
    linarith only [he,hv,hh,extra D hg.le ha]
  · unfold m p E
    linarith only [pay_population (g := g) D W H Z S]
  · have hh : Radial.faceSum (charge f g k r) W E =
        Radial.faceSum (Radial.higher g) W E + Radial.faceSum (Radial.surplus f g k r) W E := by
      simp only [Radial.faceSum,charge,sum_add_distrib]
    dsimp only [m,E] at hh ⊢
    linarith only [hb,hh]

/-- Local comparison on any output set G. The charged input window
can be any enlargement of its ordinary parent set. -/
theorem step (I : Finset (Box (dilate k n))) (G : Finset (Box n))
    (hI : parents k G ⊆ I) (hn : ∀ i, 2*D.m < dilate k n i)
    (choice : Test.Draw (dilate k n)) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (hp : D.T.prob U A ≠ 0) :
    price f k D.q V G + savingRate D * Radial.faceSum (charge f g k r) U I ≤
      r * price g k D.q U (D.guard I G) +
        2 * Radial.majorant k * Radial.paid f k n (D.replaced choice A U) V G := by
  let H := D.buffer I G
  let P := D.guard I G
  let S := D.T.chosen (Test.priority choice) A ∩ H.biUnion (box (D.R+2))
  have hi (x) (hx : x ∈ I) : box (D.l+7) x ⊆ H :=
    fun _ hy => mem_union_left _ (mem_biUnion.mpr ⟨x,hx,hy⟩)
  have ht : H ⊆ P := fun x hx => mem_biUnion.mpr ⟨x,hx,CoverBox.center _ _⟩
  have hh : S.biUnion (box 2) ⊆ P := by
    intro x hx
    obtain ⟨o,ho,hxo⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,hoy⟩ := mem_biUnion.mp (mem_inter.mp ho).2
    have hyx := @CoverBox.add 4 (dilate k n) (D.R+2) 2 y o x hoy hxo
    rw [show D.R+2+2 = D.R+4 by omega] at hyx
    exact mem_biUnion.mpr ⟨y,hy,hyx⟩
  exact compare hD hf hg T hr hr' hcost hs hn hp rfl hi
    (fun x hx => (parents_include k G x hx).trans hI) ht hh inter_subset_left
    (fun x hx o ho hox => mem_inter.mpr ⟨ho,mem_biUnion.mpr ⟨x,hx,hox⟩⟩)

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge.RadialCover
