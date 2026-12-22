import Mettapedia.QuantumTheory.YangMills.CenteredWallAction

/-!
# Propagation of finite symmetric variations through a Wilson step

The two rotated densities can use opposite translations of the fine
variables. Disintegration over the selected links makes the translations
constant on each fiber. This also handles a discontinuous choice of
translation at the boundary between the two kinds of row.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Wall

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector expChart logChart scalar_expChart expChart_logChart norm_logChart
  norm_vector_eq_sin_arccos scalar_vector_injective)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonBlockIntegration.Thermal (potential_eq scalar scalar_bounds)
open SU2WilsonAveragedKernel (rho rho_pos)
open WilsonBianchi (potential_conjugate)
open WilsonBlockElimination (partition_pos)
open WilsonPinnedIntegral (pin pinMap average average_pos integral_average)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open SU2WilsonAngularPrice (lift row)

private lemma geometric {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 2*log x ≤ log y + log z) : 2*x ≤ y+z := by
  have he (w : ℝ) (hw : 0 < w) : x * (log w-log x+1) ≤ w := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hx.le).trans_eq ?_
    rw [exp_sub,exp_log hx,exp_log hw,mul_div_cancel₀ _ hx.ne']
  linarith only [he y hy,he z hz,mul_le_mul_of_nonneg_left h hx.le]

theorem log_pair {X : Type} [MeasureSpace X] [TopologicalSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X] [IsProbabilityMeasure (volume : Measure X)]
    (F G H : C(X,ℝ)) (hf : ∀ x, 0 < F x) (hg : ∀ x, 0 < G x) (hh : ∀ x, 0 < H x)
    {c : ℝ} (h : ∀ x, 2 * log (F x) - log (G x) - log (H x) ≤ c) :
    2 * log (∫ x, F x) - log (∫ x, G x) - log (∫ x, H x) ≤ c := by
  have hi := partition_pos volume F hf
  have hj := partition_pos volume G hg
  have hk := partition_pos volume H hh
  let d := (log (∫ x, G x) + log (∫ x, H x) + c)/2
  have he : 2 * (∫ x, F x) / Real.exp d ≤ (∫ x, G x)/(∫ x, G x) + (∫ x, H x)/(∫ x, H x) := by
    rw [mul_div_assoc,← integral_div,← integral_const_mul,← integral_div,← integral_div,
      ← integral_add ((integrable_continuous_fun volume G.continuous).div_const _)
        ((integrable_continuous_fun volume H.continuous).div_const _)]
    refine integral_mono (((integrable_continuous_fun volume F.continuous).div_const _).const_mul _)
      (((integrable_continuous_fun volume G.continuous).div_const _).add
      ((integrable_continuous_fun volume H.continuous).div_const _)) (fun x => ?_)
    apply geometric (div_pos (hf x) (exp_pos d)) (div_pos (hg x) hj) (div_pos (hh x) hk)
    rw [log_div (hf x).ne' (exp_pos d).ne',log_exp,log_div (hg x).ne' hj.ne',
      log_div (hh x).ne' hk.ne']
    dsimp only [d]
    linarith only [h x]
  rw [div_self hj.ne',div_self hk.ne',div_le_iff₀ (exp_pos _)] at he
  have ht := (Real.log_le_iff_le_exp hi).mpr (show (∫ x, F x) ≤ Real.exp d by linarith)
  dsimp only [d] at ht
  linarith only [ht]

section Fiber
variable {ι : Type} [Fintype ι]

theorem translate (S : Finset ι) (G : C(ι → SU2,ℝ)) (b X : ι → SU2)
    (hx : ∀ i ∈ S, X i = 1) :
    (∫ u, G (X * pin S b u)) = average volume S G b := by
  have he (u) : X * pin S b u = pin S b (X*u) := by
    funext l
    by_cases h : l ∈ S <;> simp [pin,h,hx]
  have hm : MeasurePreserving (fun u : ι → SU2 => X*u) volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      (fun l => measurePreserving_mul_left volume (X l))
  have hc : Continuous (pin S b : (ι → SU2) → (ι → SU2)) :=
    (pinMap S).continuous.comp (continuous_const.prodMk continuous_id)
  simp_rw [he]
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (ι → SU2)))
    hm.measurable (G.continuous.comp hc).stronglyMeasurable
  rw [hm.map_eq] at hi
  exact hi.symm

theorem fiber (S : Finset ι) (F G H : C(ι → SU2,ℝ)) (hf : ∀ x, 0 < F x)
    (hg : ∀ x, 0 < G x) (hh : ∀ x, 0 < H x) {c : ℝ}
    (h : ∀ b : ι → SU2, ∃ X : ι → SU2, (∀ i ∈ S, X i = 1) ∧
      ∀ u, (∀ i ∈ S, u i = b i) →
        2 * log (F u) - log (G (X*u)) - log (H (X⁻¹*u)) ≤ c) :
    2 * log (∫ x, F x) - log (∫ x, G x) - log (∫ x, H x) ≤ c := by
  rw [volume_pi,← integral_average volume S F,← integral_average volume S G,
    ← integral_average volume S H]
  apply log_pair _ _ _ (average_pos volume S F hf) (average_pos volume S G hg)
    (average_pos volume S H hh)
  intro b
  obtain ⟨X,hx,he⟩ := h b
  let A : C(ι → SU2, ι → SU2) :=
    ⟨pin S b, (pinMap S).continuous.comp (continuous_const.prodMk continuous_id)⟩
  rw [← translate S G b X hx,← translate S H b X⁻¹ (fun i hi => by simp [hx i hi])]
  refine log_pair (F.comp A) ⟨fun u => G (X * A u), by fun_prop⟩
    ⟨fun u => H (X⁻¹ * A u), by fun_prop⟩ (fun u => hf _) (fun u => hg _) (fun u => hh _)
    (fun u => he (pin S b u) (fun i hi => by simp [pin,hi]))
end Fiber


def angle (g : SU2) := arccos (scalar g)

lemma angle_exp {A : Vector} (h : ‖A‖ ≤ π) : angle (expChart A) = ‖A‖ := by
  rw [angle,scalar_expChart,arccos_cos (norm_nonneg A) h]

lemma angle_one : angle (1 : SU2) = 0 := by
  simpa using angle_exp (A := 0) (by simp [Real.pi_pos.le])

lemma principal (g : SU2) : ∃ A : Vector, expChart A = g ∧ ‖A‖ = angle g := by
  rcases (scalar_bounds g).1.eq_or_lt with he|hl
  · let A : Vector := EuclideanSpace.single 0 π
    have ha : ‖A‖ = π := by simp [A,abs_of_pos Real.pi_pos]
    have hs : scalar (expChart A) = scalar g := by rw [scalar_expChart,ha,Real.cos_pi,he]
    have hz (v : SU2) (hv : scalar v = scalar g) :
        SU2WilsonCoordinates.vector v = 0 := by
      rw [← norm_eq_zero,norm_vector_eq_sin_arccos,hv,← he,arccos_neg_one,sin_pi]
    exact ⟨A,scalar_vector_injective hs ((hz _ hs).trans (hz g rfl).symm),
      by rw [angle,ha,← he,arccos_neg_one]⟩
  · exact ⟨logChart g,expChart_logChart g hl,norm_logChart g hl⟩

lemma isometric (g h : SU2) : angle (g⁻¹*h*g) = angle h := by
  have he := potential_conjugate g⁻¹ h
  rw [inv_inv,potential_eq,potential_eq] at he
  exact congrArg arccos (by linarith : scalar (g⁻¹*h*g) = scalar h)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

abbrev Config (n : Axis → ℕ) := Field (Box n) SU2

def square (X : Config n) := ∑ l, angle (X l)^2

/-- Global paired geodesic comparison, in rotations supported in S. -/
def Variation (S : Finset (Box n × Axis)) (W : C(Config n,ℝ)) (K : ℝ) : Prop :=
  ∀ X : Config n, (∀ l, l ∉ S → X l = 1) → ∀ U,
    2*log (W U) - log (W (X*U)) - log (W (X⁻¹*U)) ≤ K*square X

theorem entry (hk : 1 ≤ k) {β : ℝ} (hb : 0 ≤ β) :
    Variation (links k n) (wilson (unit (dilate k n)) β) (6*β) := by
  intro X hx U
  have ht (g : SU2) : potential g ≤ angle g^2 / 2 := by
    have ha := SU2WilsonAngularPrice.upper (angle g)
    rw [SU2WilsonAngularPrice.cost,angle,cos_arccos (scalar_bounds g).1 (scalar_bounds g).2] at ha
    rwa [potential_eq]
  have hs := sum_le_sum (s := univ) (fun l _ => ht (X l))
  rw [← sum_div] at hs
  simp only [wilson,ContinuousMap.coe_mk,Real.log_exp,square]
  linarith only [mul_le_mul_of_nonneg_left (action_bound hk hx U) hb,
    mul_le_mul_of_nonneg_left hs hb]


def shift (k : ℕ) (n : Axis → ℕ) (b : Config (dilate k n)) (Y : Config n) :
    Config (dilate k n) :=
  Function.extend (middle k n)
    (fun l => (start k n b l)⁻¹ * Y l * start k n b l) (fun _ => 1)

lemma shift_on (b : Config (dilate k n)) (Y : Config n) (l : Box n × Axis) :
    shift k n b Y (middle k n l) = (start k n b l)⁻¹ * Y l * start k n b l :=
  (middle_inj k n).extend_apply _ _ l

lemma shift_off (b : Config (dilate k n)) (Y : Config n) (l : Box (dilate k n) × Axis)
    (hl : l ∉ links k n) : shift k n b Y l = 1 :=
  Function.extend_apply' _ _ _ (by simpa [links] using hl)

lemma shift_inverse (b : Config (dilate k n)) (Y : Config n) :
    (shift k n b Y)⁻¹ = shift k n b Y⁻¹ := by
  funext l
  by_cases hl : l ∈ links k n
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    rw [Pi.inv_apply,shift_on,shift_on,Pi.inv_apply]
    group
  · rw [Pi.inv_apply,shift_off _ _ _ hl,shift_off _ _ _ hl,inv_one]

lemma shift_square (b : Config (dilate k n)) (Y : Config n) :
    square (shift k n b Y) = square Y := by
  unfold square
  rw [← sum_subset (subset_univ (links k n)) (by
    intro l _ hl
    rw [shift_off _ _ _ hl,angle_one]
    norm_num),links,sum_image (middle_inj k n).injOn]
  exact sum_congr rfl fun l _ => by rw [shift_on,isometric]

lemma shift_center {U b : Config (dilate k n)} (h : Same k n U b)
    (Y : Config n) (l : Box n × Axis) :
    (rectangle k n).center (shift k n b Y * U) l =
      SU2WilsonAngularPrice.mean (rest k n b l) (fraction k) (Y l * strand k n U l) := by
  have hh : Same k n (shift k n b Y * U) U := by
    intro i hi
    rw [Pi.mul_apply,shift_off _ _ i hi,one_mul]
  rw [center,rest_eq hh,rest_eq h,hh.strand_eq l (Y l) (by rw [Pi.mul_apply,shift_on,h.start_eq])]
  rfl

variable {s a K : ℝ}

private theorem rotate (hk : 1 ≤ k) (ha : 0 ≤ a) (hap : a ≤ fraction k)
    (hs : 0 ≤ s) (b : Config (dilate k n)) (X V : Config n) :
    let B := rectangle k n
    ∃ Y : Config n, square Y ≤ a^2 * square X ∧
      ∀ U, Same k n U b →
      2*log (B.density s (V,U)) -
        log (B.density s (X*V,shift k n b Y * U)) -
        log (B.density s (X⁻¹*V,(shift k n b Y)⁻¹ * U)) ≤
          (s*(1-fraction k*a)^2 + 2*fraction k*a^2)*square X := by
  choose A he hf using fun l => principal (X l)
  have ht (l) : ‖A l‖ ≤ π := (hf l).trans_le (Real.arccos_le_pi _)
  let Y : Config n := fun l => lift (fraction k) a (A l) (rest k n b l)
  have hp := fraction_le hk
  have hu : a ≤ 1 := by linarith
  refine ⟨Y,?_,?_⟩
  · rw [square,square,mul_sum]
    apply sum_le_sum
    intro l _
    dsimp [Y,lift]
    split
    · rw [angle_one]
      simpa using mul_nonneg (sq_nonneg a) (sq_nonneg (angle (X l)))
    · have hq : ‖a • A l‖ = a * ‖A l‖ := by rw [norm_smul,Real.norm_of_nonneg ha]
      rw [angle_exp (by rw [hq];exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (ht l)),
        hq,hf,mul_pow]
  · intro U h
    let B := rectangle k n
    have hl (W : Config n) (T : Config (dilate k n)) :
        log (B.density s (W,T)) = ∑ l, log (rho s (B.center T l) (W l)) := by
      change log (∏ l, rho s (B.center T l) (W l)) = _
      rw [Real.log_prod fun _ _ => (rho_pos ..).ne']
    rw [shift_inverse,hl,hl,hl,mul_sum,← sum_sub_distrib,← sum_sub_distrib,square,mul_sum]
    refine sum_le_sum fun l _ => ?_
    dsimp only [B,Pi.mul_apply,Pi.inv_apply]
    rw [center,rest_eq h,shift_center h,shift_center h,Pi.inv_apply]
    have hr := row hs (fraction_pos k).le (show fraction k ≤ 1/12 by linarith)
      (norm_rest k n b l) (strand k n U l) (V l) (ht l) ha hap
    dsimp only at hr
    rw [he,hf] at hr
    exact hr

lemma Variation.restrict {S T : Finset (Box n × Axis)} {W : C(Config n,ℝ)}
    (h : Variation S W K) (ht : T ⊆ S) : Variation T W K :=
  fun X hx => h X (fun l hl => hx l (fun hm => hl (ht hm)))

lemma Variation.weaken {S : Finset (Box n × Axis)} {W : C(Config n,ℝ)} {R : ℝ}
    (h : Variation S W K) (hr : K ≤ R) : Variation S W R := by
  intro X hx U
  exact (h X hx U).trans (mul_le_mul_of_nonneg_right hr (sum_nonneg fun _ _ => sq_nonneg _))

/-- A bound only on the fine wall links implies an unrestricted
bound on the generated log density. The input need not be a Wilson action. -/
theorem Variation.step {W : C(Config (dilate k n),ℝ)} (hw : ∀ U, 0 < W U)
    (h : Variation (links k n) W K) (hK : 0 ≤ K) (hk : 1 ≤ k)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (hap : a ≤ fraction k) :
    Variation univ ((rectangle k n).output s W)
      (s*(1-fraction k*a)^2 + (K+2*fraction k)*a^2) := by
  intro X _ V
  let B := rectangle k n
  let F (A : Config n) : C(Config (dilate k n),ℝ) :=
    ⟨fun U => W U * B.density s (A,U),
      W.continuous.mul ((B.density s).continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hf (A U) : 0 < F A U := mul_pos (hw U) (B.density_pos ..)
  have he (A U) : log (F A U) = log (W U) + log (B.density s (A,U)) :=
    Real.log_mul (hw U).ne' (B.density_pos ..).ne'
  refine fiber (links k n)ᶜ (F V) (F (X*V)) (F (X⁻¹*V)) (hf _) (hf _) (hf _) ?_
  intro b
  obtain ⟨Y,hy,hr⟩ := rotate hk ha hap hs b X V
  refine ⟨shift k n b Y,fun i hi => shift_off b Y i (mem_compl.mp hi),?_⟩
  intro U hu
  have hit : Same k n U b := fun i hi => hu i (mem_compl.mpr hi)
  have hv := h (shift k n b Y) (shift_off b Y) U
  rw [shift_square] at hv
  rw [he,he,he]
  dsimp only [B]
  linarith only [hv,hr U hit,mul_le_mul_of_nonneg_left hy hK]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Wall
