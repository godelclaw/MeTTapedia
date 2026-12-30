import Mettapedia.QuantumTheory.YangMills.CenteredTileBand
import Mettapedia.QuantumTheory.YangMills.RepairEscape

/-!
# Comparing quadratic bands before and after the local replacements

Every changed square has an original witness on the incoming window.
Consequently the cubic cost of the original field pays for the changes
to the threshold potential and to the cubic moment. The estimates use
the same windows and discrepancy as the unthresholded energy comparison.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.PuncturedGauge

open CenteredConnectors CenteredWords SU2CenteredBlock CenteredTileBound
open CenteredTileBound.Exchange
open SU2WilsonBlockPilot (SU2)
open Mettapedia.Combinatorics.PolymerGas
open CoverBox (box)

variable {n : Axis → ℕ} {t : ℝ} {S : Finset (Box n)} {r k : ℕ}

/-- All bounded face costs can use the same set of witnesses. -/
theorem observable_cover (g : ℝ → ℝ) (hg : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → 0 ≤ g x ∧ g x ≤ 16)
    (I : Finset (Box n)) (U W : Field (Box n) SU2)
    (G : Finset (Box n))
    (h : ∀ x ∈ I, x ∉ S.biUnion (box r) → x ∈ G ∧ ∀ i j, front U x i j = front W x i j) :
    (∑ i, ∑ j, ∑ x ∈ I, g (front U x i j)) ≤
      (∑ i, ∑ j, ∑ x ∈ G, g (front W x i j)) + 2 * cubeCost r * #S := by
  let f (V : Field (Box n) SU2) (x) := ∑ i, ∑ j, g (front V x i j)
  have hn (V : Field (Box n) SU2) (x) : 0 ≤ f V x := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => (hg _ (front_nn _ _ _ _) (front_le _ _ _ _)).1
  have hb (x) : f U x ≤ 256 := by
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (hg _ (front_nn U x i j) (front_le U x i j)).2) ?_
    norm_num [Axis]
  let D := S.biUnion (box r)
  have he : (∑ x ∈ D, f U x) ≤ 2 * cubeCost r * #S := by
    refine (sum_le_sum (s := D) fun x _ => hb x).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc : (#D:ℝ) ≤ #S * (2*(r:ℝ)+1)^4 := by exact_mod_cast covered_card r S
    unfold cubeCost
    linarith only [hc]
  have hs : I \ D ⊆ G := fun x hx => (h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).1
  have hu : ∑ x ∈ I \ D, f U x = ∑ x ∈ I \ D, f W x := by
    exact sum_congr rfl fun x hx => by
      simp only [f,(h x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).2]
  rw [reorder,reorder]
  change ∑ x ∈ I, f U x ≤ ∑ x ∈ G, f W x + _
  have hadd : I \ D = I \ (I ∩ D) := by ext; simp
  rw [← sum_sdiff (show I ∩ D ⊆ I from inter_subset_left),← hadd,hu]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hn W x))
    ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun x _ _ => hn U x)).trans he)

private theorem bounded_band (ht : 0 ≤ t) (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 2) :
    0 ≤ bandEnergy t x ∧ bandEnergy t x ≤ 16 := by
  obtain ⟨hl,hr⟩ := bandEnergy_bounds ht hx
  constructor <;> nlinarith

theorem potential_cover (ht : 0 ≤ t) (I : Finset (Box n)) (U W : Field (Box n) SU2)
    (G : Finset (Box n))
    (h : ∀ x ∈ I, x ∉ S.biUnion (box r) → x ∈ G ∧ ∀ i j, front U x i j = front W x i j) :
    potential t U I ≤ potential t W G + 2 * cubeCost r * #S :=
  observable_cover (bandEnergy t) (bounded_band ht) I U W G h

theorem enlarge_pair (ht : 0 ≤ t) (U : Field (Box n) SU2) (I P : Finset (Box n)) :
    potential t U P ≤ potential t U I + 3 * faces U (P \ I) 2 ∧
    faces U P 3 ≤ faces U I 3 + 4 * faces U (P \ I) 2 := by
  have he (f : Axis → Axis → Box n → ℝ) (hf : ∀ i j x, 0 ≤ f i j x) :
      (∑ i, ∑ j, ∑ x ∈ P, f i j x) ≤
      (∑ i, ∑ j, ∑ x ∈ I, f i j x) + ∑ i, ∑ j, ∑ x ∈ P \ I, f i j x := by
    rw [reorder,reorder,reorder,← sum_union (disjoint_sdiff_self_right)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _ _)
    intro x hx
    by_cases h : x ∈ I
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have h₁ := he (fun i j x => bandEnergy t (front U x i j))
    (fun i j x => le_trans (by positivity) (bandEnergy_bounds ht (front_nn _ _ _ _)).1)
  have h₂ := he (fun i j x => (front U x i j)^3)
    (fun _ _ _ => pow_nonneg (front_nn _ _ _ _) _)
  exact ⟨h₁.trans (add_le_add le_rfl (potential_bounds U _ ht).2),
    h₂.trans (add_le_add le_rfl ((cubic_le U 1 _).trans
      (mul_le_mul_of_nonneg_left (energy_sandwich U _ _).2 (by norm_num))))⟩

namespace Scheme

variable (D : Scheme k) [∀ i, NeZero (n i)]
    (I : Finset (Box (dilate k n))) (G : Finset (Box n))

def editFactor := 2 * cubeCost (D.R+4) / (D.T.θ/2)^3

theorem editFactor_pos : 0 < D.editFactor := by
  have := D.T.θ_pos
  have := cubeCost_pos (D.R+4)
  unfold editFactor
  positivity

theorem edit_cost (hn : ∀ i, 2*D.m < dilate k n i)
    (rank : Box (dilate k n) ↪ ℕ) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2)
    (hp : D.T.prob U A ≠ 0)
    (g : ℝ → ℝ) (hg : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → 0 ≤ g x ∧ g x ≤ 16) :
    let W := D.replaced rank A U
    let P := D.incoming G true
    let cost := D.editFactor * faces U P 3
    (∑ i, ∑ j, ∑ x ∈ parents k G, g (front W x i j)) ≤
      (∑ i, ∑ j, ∑ x ∈ P, g (front U x i j)) + cost := by
  intro W P cost
  let S := peaks U P (D.T.θ/2)
  have hh (x) (hx : x ∈ parents k G) (h : x ∉ S.biUnion (box (D.R+4))) :
      x ∈ P ∧ ∀ i j, front W x i j = front U x i j := by
    refine ⟨D.guard_contains G hx (CoverBox.center _ _),?_⟩
    intro i j
    apply front_off hn
    intro h'
    obtain ⟨o,ho,hxo⟩ := mem_biUnion.mp h'
    have hl := (Test.checked hp (Test.mem_chosen.mp ho).1).1
    obtain ⟨y,hy,a,b,he⟩ := positive_peak U o
    have hyx := CoverBox.add (CoverBox.symm hxo) hy
    rw [show D.R+2+2 = D.R+4 by omega] at hyx
    rw [he] at hl
    exact h (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨D.guard_contains G hx hyx,a,b,hl.le⟩,
      CoverBox.symm hyx⟩)
  have hm : 2 * cubeCost (D.R+4) * #S ≤ cost := by
    have ht' := half_pos D.T.θ_pos
    have he := mul_le_mul_of_nonneg_left (peak_count P U ht'.le 3) D.editFactor_pos.le
    refine le_trans (le_of_eq ?_) he
    rw [editFactor,← mul_assoc,div_mul_cancel₀ _ (pow_pos ht' _).ne']
  exact (observable_cover g hg _ W U _ hh).trans (add_le_add le_rfl hm)

theorem edits (hn : ∀ i, 2*D.m < dilate k n i)
    (rank : Box (dilate k n) ↪ ℕ) (A : Box (dilate k n) → Bool)
    (U : Field (Box (dilate k n)) SU2)
    (hp : D.T.prob U A ≠ 0) (ht : 0 ≤ t) :
    let W := D.replaced rank A U
    let P := D.incoming G true
    let cost := D.editFactor * faces U P 3
    potential t W (parents k G) ≤ potential t U P + cost ∧
    faces W (parents k G) 3 ≤ faces U P 3 + cost := by
  exact ⟨D.edit_cost G hn rank A U hp (bandEnergy t) (bounded_band ht),
    D.edit_cost G hn rank A U hp (fun x => x^3) (fun x hx hu =>
      ⟨pow_nonneg hx _, (pow_le_pow_left₀ hx hu 3).trans (by norm_num)⟩)⟩

def noiseFactor (k : ℕ) (c : ℝ) :=
  64 * localFactor k + 512 * (4 * localFactor k + c)

def inputFactor (k : ℕ) (c : ℝ) :=
  4 * neighborhoodFactor k + cubicSpread k * (4 * localFactor k + c)

def back (c : ℝ) :=
  inputFactor k c + (1 + inputFactor k c) * D.editFactor

theorem inputFactor_nn {c : ℝ} (hc : 0 ≤ c) : 0 ≤ inputFactor k c := by
  have := local_pos k
  have := neighborhood_nn k
  have := cubicSpread_nn k
  unfold inputFactor
  positivity

theorem inputFactor_mono (k : ℕ) : Monotone (inputFactor k) := by
  intro x y h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (cubicSpread_nn k))

theorem back_mono : Monotone D.back := by
  intro x y h
  have hh := inputFactor_mono k h
  exact add_le_add hh (mul_le_mul_of_nonneg_right (add_le_add le_rfl hh) D.editFactor_pos.le)

theorem back_nn {c : ℝ} (hc : 0 ≤ c) : 0 ≤ D.back c := by
  have := inputFactor_nn (k := k) hc
  have := D.editFactor_pos
  unfold back
  positivity

theorem noiseFactor_mono (k : ℕ) : Monotone (noiseFactor k) := by
  intro x y h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by norm_num))

/-- The measured field is always the original one. On an ordinary
step the two extra costs for edits can simply be overestimated. -/
theorem import_band (U W : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2)
    (P : Finset (Box (dilate k n))) (ht : 0 ≤ t) {c : ℝ} (hc : 0 ≤ c)
    (hp : potential t W (parents k G) ≤ potential t U P + D.editFactor * faces U P 3)
    (hf : faces W (parents k G) 3 ≤ faces U P 3 + D.editFactor * faces U P 3) :
    potential t V G + occupation (4*t) V G + c * faces V G 3 ≤
      potential t U I + D.back c * faces U I 3 +
      (3 + 4 * D.back c) * faces U (P \ I) 2 +
      noiseFactor k c * patchNoise k n W V G := by
  have hb := band_step W V (parents k G) G D.odd (parents_include _ _) ht
  have hu := cubic_step W V (parents k G) G (parents_include _ _)
  have he : potential t V G + occupation (4*t) V G + c * faces V G 3 ≤
      potential t W (parents k G) + inputFactor k c * faces W (parents k G) 3 +
      noiseFactor k c * patchNoise k n W V G := by
    unfold inputFactor noiseFactor
    linarith only [hb,mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 4 * localFactor k + c by have := local_pos k; positivity)]
  have he' : potential t W (parents k G) + inputFactor k c * faces W (parents k G) 3 ≤
      potential t U P + D.back c * faces U P 3 := by
    unfold back
    linarith only [hp,mul_le_mul_of_nonneg_left hf (inputFactor_nn (k := k) hc)]
  obtain ⟨hl,hr⟩ := enlarge_pair ht U I P
  linarith only [he,he',hl,mul_le_mul_of_nonneg_left hr (D.back_nn hc)]

/-- The integer counts the number of untested steps up to the next
test or the end. Its bound is independent of the total depth. -/
def carry : ℕ → ℝ
  | 0 => 0
  | n+1 => D.back (carry n)

theorem carry_nn (j : ℕ) : 0 ≤ D.carry j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact D.back_nn ih

theorem carry_mono : Monotone D.carry := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact D.carry_nn 1
  | succ j ih => exact D.back_mono ih

def multiplier (m : ℕ) := D.carry (m+1) / D.localRate

theorem multiplier_nn (m : ℕ) : 0 ≤ D.multiplier m :=
  div_nonneg (D.carry_nn _) D.localRate_pos.le

def scalePrice (m : ℕ) := 3 + 4 * D.carry (m+1) + D.multiplier m

def drawPrice (m : ℕ) := noiseFactor k (D.carry m) + D.multiplier m * noisePrice k

theorem scalePrice_pos (m : ℕ) : 0 < D.scalePrice m := by
  have := D.carry_nn (m+1)
  have := D.multiplier_nn m
  unfold scalePrice
  positivity

theorem drawPrice_pos (m : ℕ) : 0 < D.drawPrice m := by
  have := D.carry_nn m
  have := D.multiplier_nn m
  have := local_pos k
  have := price_pos k
  unfold drawPrice noiseFactor
  positivity

def level (m j : ℕ) (t : ℝ) (U : Field (Box n) SU2) (H : Finset (Box n)) :=
  potential t U H + D.carry j * faces U H 3 + D.multiplier m * budget k D.q U H

theorem level_nn (m j : ℕ) (ht : 0 ≤ t) (U : Field (Box n) SU2) :
    0 ≤ D.level m j t U G :=
  add_nonneg (add_nonneg ((mul_nonneg (by norm_num) (faces_nn U G 2)).trans
    (potential_bounds U G ht).1) (mul_nonneg (D.carry_nn _) (faces_nn U G 3)))
    (mul_nonneg (D.multiplier_nn _) (budget_nn _ _ _ _))

theorem level_upper {m j : ℕ} (hj : j ≤ m+1) (ht : 0 ≤ t) (U : Field (Box n) SU2) :
    D.level m j t U G ≤ D.scalePrice m * faces U G 2 := by
  have hc := (cubic_le U k G).trans (mul_le_mul_of_nonneg_left (energy_sandwich U G k).2
    (by norm_num))
  have hs := mul_le_mul hc (D.carry_mono hj) (D.carry_nn _) (mul_nonneg (by norm_num)
    (faces_nn _ _ _))
  unfold level scalePrice
  linarith only [hs,(potential_bounds U G ht).2,
    mul_le_mul_of_nonneg_left (budget_upper D.q U G k) (D.multiplier_nn m)]

variable [∀ i, NeZero (dilate k n i)] {m j : ℕ}

theorem ordinary_band (hj : j ≤ m) (ht : 0 ≤ t)
    (U : Field (Box (dilate k n)) SU2) (V : Field (Box n) SU2) :
    D.level m j t V G + occupation (4*t) V G ≤ D.level m (j+1) t U I +
      D.scalePrice m * faces U (D.incoming G false \ I) 2 +
      D.drawPrice m * patchNoise k n U V G := by
  let P := parents k G
  have he := mul_nonneg D.editFactor_pos.le (faces_nn U P 3)
  have hh := D.import_band I G U U V P ht (D.carry_nn j)
    (le_add_of_nonneg_right he) (le_add_of_nonneg_right he)
  have hb := D.ordinary_flux I G U V
  change budget k D.q V G + (0 - faces U (P \ I) 2) ≤ _ at hb
  have hc : D.back (D.carry j) ≤ D.carry (m+1) := D.carry_mono (Nat.succ_le_succ hj)
  have hs := mul_le_mul_of_nonneg_right hc (faces_nn U (P \ I) 2)
  have hn := mul_le_mul_of_nonneg_right (noiseFactor_mono k (D.carry_mono hj)) (noise_nn V G U)
  unfold level scalePrice drawPrice
  rw [show D.carry (j+1) = D.back (D.carry j) from rfl,show D.incoming G false = P from rfl]
  linarith only [hh,hs,hn,mul_le_mul_of_nonneg_left hb (D.multiplier_nn m)]

/-- The extra cubic term has paid for the whole following ordinary run
at the instant of the repair test. The test can have no replacements. -/
theorem repaired_band (hj : j ≤ m) (ht : 0 ≤ t)
    (hn : ∀ i, 2*D.m < dilate k n i) (rank : Box (dilate k n) ↪ ℕ)
    (A : Box (dilate k n) → Bool) (U : Field (Box (dilate k n)) SU2)
    (V : Field (Box n) SU2) (hp : D.T.prob U A ≠ 0) :
    D.level m j t V G + occupation (4*t) V G ≤ D.level m 0 t U I +
      D.scalePrice m * faces U (D.incoming G true \ I) 2 +
      D.drawPrice m * patchNoise k n (D.replaced rank A U) V G := by
  let P := D.incoming G true
  let W := D.replaced rank A U
  obtain ⟨hl,hr⟩ := D.edits G hn rank A U hp ht
  have hh := D.import_band I G U W V P ht (D.carry_nn j) hl hr
  have hb := D.repair_flux I G hn rank A U V hp
  change budget k D.q V G + (D.recovered I G U - faces U (P \ I) 2) ≤ _ at hb
  have hc : D.back (D.carry j) ≤ D.carry (m+1) := D.carry_mono (Nat.succ_le_succ hj)
  have hs := mul_le_mul_of_nonneg_right hc (faces_nn U (P \ I) 2)
  have hx := mul_le_mul_of_nonneg_right hc (faces_nn U I 3)
  have hz := mul_le_mul_of_nonneg_left (D.recovered_ge I G U) (D.multiplier_nn m)
  rw [← mul_assoc,show D.multiplier m * D.localRate = D.carry (m+1)
    from div_mul_cancel₀ _ D.localRate_pos.ne'] at hz
  have hN := mul_le_mul_of_nonneg_right (noiseFactor_mono k (D.carry_mono hj)) (noise_nn V G W)
  unfold level scalePrice drawPrice
  rw [show D.carry 0 = 0 from rfl]
  change _ ≤ _ + _ * faces U (P \ I) 2 + _ * patchNoise k n W V G
  linarith only [hh,hs,hx,hz,hN,mul_le_mul_of_nonneg_left hb (D.multiplier_nn m)]

end Scheme

end Mettapedia.QuantumTheory.YangMills.PuncturedGauge
