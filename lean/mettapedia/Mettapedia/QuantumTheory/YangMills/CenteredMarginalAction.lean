import Mettapedia.QuantumTheory.YangMills.CenteredWilsonClusters
import Mettapedia.QuantumTheory.YangMills.CenteredStarPerturbation
import Mettapedia.QuantumTheory.YangMills.SU2HaarCap

/-!
# Local action of the actual centered marginal

A finite-temperature comparison to minimization on one inverse stencil.
The input can be the output of any earlier centered history. The Haar volume
in the lower bound is charged only on the active input links. Opposite
rotations avoid differentiating the length of a mean at zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset Real
open scoped Classical Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills

open SU2WilsonBlockPilot (SU2)
open CenteredTileBound (gap)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

namespace SU2HaarCap

variable {ι : Type} [Fintype ι] {r : ℝ}

/-- Integrating a comparison on selected coordinates. -/
theorem subset_lower (hr : 0 < r) (hu : r ≤ 1) (D : Finset ι) (x : ι → SU2)
    {F : (ι → SU2) → ℝ} (hi : Integrable F volume) (hF : ∀ v, 0 ≤ F v)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ v, (∀ i ∈ D, gap (v i) (x i) ≤ r) → a ≤ F v) :
    a * (r^3/96)^D.card ≤ ∫ v, F v := by
  let f (i : ι) (v : SU2) := if i ∈ D then cap r (x i) v else 1
  have hn (i : ι) (v : SU2) : 0 ≤ f i v := by
    unfold f cap
    split_ifs <;> norm_num
  have hvol : (r^3/96)^D.card ≤ ∫ v : ι → SU2, ∏ i, f i (v i) := by
    rw [volume_pi,integral_fintype_prod_eq_prod f,← prod_const]
    rw [← prod_subset (subset_univ D) (f := fun i => ∫ v, f i v) (by
      intro i _ h
      simp [f,h])]
    refine prod_le_prod₀ (fun _ _ => by positivity) (fun i h => ?_)
    simpa only [f,h,ite_true] using cap_lower hr hu (x i)
  refine (mul_le_mul_of_nonneg_left hvol ha).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun v =>
    mul_nonneg ha (prod_nonneg fun i _ => hn i _)) hi (ae_of_all _ fun v => ?_)
  by_cases hv : ∀ i ∈ D, gap (v i) (x i) ≤ r
  · have hh (i : ι) : f i (v i) = 1 := by
      by_cases h : i ∈ D
      · simp [f,h,cap,hv i h]
      · simp [f,h]
    simpa only [hh,prod_const_one,mul_one] using hc v hv
  · push Not at hv
    obtain ⟨i,h,hv⟩ := hv
    have hh : f i (v i) = 0 := by simp [f,h,cap,not_le.mpr hv]
    dsimp only
    rw [prod_eq_zero (mem_univ i) hh,mul_zero]
    exact hF v

end SU2HaarCap

namespace SU2CenteredBlock.HaarVolume

open CenteredConnectors CenteredWords Exterior
open SU2WilsonCoordinates (quaternion quaternion_one norm_quaternion_sub_one_sq)
open SU2WilsonBlockIntegration (potential)
open SU2WilsonAveragedKernel (rho rho_pos pairing)
open SU2WilsonAveragedClassical (kernelCorrection relativeKernelCost
  relativeKernelCost_ge relativeKernelCost_le)
open SU2WilsonForwardNoise (square)
open WilsonPinnedIntegral (pin average_local)
open SU2CenteredBlock.Tree (Edge)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {W : C(Config n,ℝ)} {z r : ℝ}

private theorem pair_exp {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 2 * d ≤ log a + log b) : 2 * Real.exp d ≤ a + b := by
  have ht : 2 ≤ Real.exp (log a - d) + Real.exp (log b - d) := by
    linarith only [h,add_one_le_exp (log a - d),add_one_le_exp (log b - d)]
  rw [exp_sub,exp_log ha,exp_sub,exp_log hb,← add_div] at ht
  exact (le_div_iff₀ (exp_pos _)).mp ht

private theorem pair_ball (hr : 0 < r) (hu : r ≤ 1) (D : Finset (Edge n))
    (F : C(Config n,ℝ)) (hf : ∀ X, 0 < F X) {a : ℝ}
    (h : ∀ X : Config n, (∀ l ∈ D, gap (X l) 1 ≤ r) →
      2*a ≤ log (F X) + log (F X⁻¹)) :
    Real.exp (a - D.card * log (96/r^3)) ≤ ∫ X, F X := by
  have hi := integrable_continuous_fun volume F.continuous
  have hj : Integrable (fun X => F X⁻¹) volume :=
    integrable_continuous_fun volume (F.continuous.comp continuous_inv)
  have he : (∫ X : Config n, F X⁻¹) = ∫ X, F X := by
    have hm := integral_map_of_stronglyMeasurable (μ := volume) (preserving_inv n).measurable
      F.continuous.stronglyMeasurable
    rw [(preserving_inv n).map_eq] at hm
    exact hm.symm
  have hp := SU2HaarCap.subset_lower hr hu D 1
    (F := fun X => F X + F X⁻¹) (hi.add hj)
    (fun X => add_nonneg (hf X).le (hf _).le) (a := 2*Real.exp a) (by positivity)
    (fun X hx => pair_exp (hf X) (hf X⁻¹) (h X hx))
  rw [integral_add hi hj, he, ← two_mul, mul_assoc] at hp
  rw [exp_sub,exp_nat_mul,exp_log (by positivity),div_eq_mul_inv,← inv_pow,inv_div]
  exact le_of_mul_le_mul_left hp (by norm_num)

private theorem cap_price (D : Finset (Edge n)) (X : Config n)
    (hx : ∀ l ∈ D, gap (X l) 1 ≤ r) :
    ∑ i, potential (pin D X 1 i) ≤ D.card * (r^2/2) := by
  have he (v : SU2) : gap v 1 ^ 2 = 2 * potential v := by
    rw [gap,quaternion_one,norm_quaternion_sub_one_sq]
  have hz : potential (1:SU2) = 0 := by
    have hh := he 1
    rw [gap,sub_self,norm_zero] at hh
    linarith
  rw [← sum_subset (subset_univ D) (f := fun i => potential (pin D X 1 i)) (by
    intro i _ h
    simp [pin,h,hz])]
  refine (sum_le_sum (g := fun _ => r^2/2) fun i hi => ?_).trans_eq (by
    rw [sum_const,nsmul_eq_mul])
  simp only [pin,hi,ite_true]
  have hh := pow_le_pow_left₀ (show 0 ≤ gap (X i) 1 from norm_nonneg _) (hx i hi) 2
  rw [he] at hh
  linarith

theorem PairBound.ball (hp : PairBound W z) (hw : ∀ U, 0 < W U) (hz : 0 ≤ z)
    (D : Finset (Edge n)) (U X : Config n) (hx : ∀ l ∈ D, gap (X l) 1 ≤ r) :
    2 * log (partialMass D W U) - log (partialMass D W (X*U)) -
      log (partialMass D W (X⁻¹*U)) ≤ z * D.card * r^2 := by
  have hb := hp.pinned hw D (pin D X 1) U (fun i hi => by simp [pin,hi])
  have he : partialMass D W (pin D X 1 * U) = partialMass D W (X * U) :=
    average_local _ _ W _ _ (fun l h => by simp [pin,h])
  have hf : partialMass D W ((pin D X 1)⁻¹ * U) = partialMass D W (X⁻¹ * U) :=
    average_local _ _ W _ _ (fun l h => by simp [pin,h])
  rw [he,hf] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left (cap_price D X hx) (by positivity)).trans_eq ?_)
  ring

namespace MarginalAction

variable {k : ℕ} {s : ℝ} {D : Finset (Edge n)} {T : Finset (Edge (dilate k n))}

/-- Finite action in the units of the row exponent, before multiplication by precision. -/
def loss (D : Finset (Edge n)) (V : Config n) (U : Config (dilate k n)) : ℝ :=
  ∑ l ∈ D, (‖(rectangle k n).center U l‖ - pairing (V l) ((rectangle k n).center U l))

omit [∀ i, NeZero (n i)] in
theorem log_rows (hs : 0 ≤ s) (D : Finset (Edge n)) (V : Config n)
    (U : Config (dilate k n)) :
    -s * loss D V U ≤ log (restricted k n (fun _ => s) D (V,U)) ∧
    log (restricted k n (fun _ => s) D (V,U)) ≤
      -s * loss D V U + D.card * kernelCorrection s := by
  let q (l : Edge n) := (rectangle k n).center U l
  let f (l : Edge n) := ‖q l‖ - pairing (V l) (q l)
  have he (l) : -s*f l ≤ log (rho s (q l) (V l)) ∧
      log (rho s (q l) (V l)) ≤ -s*f l + kernelCorrection s := by
    have hl := relativeKernelCost_le hs (q l) (V l)
    have hu := relativeKernelCost_ge hs (q := q l) (norm_mean_le ..) (V l)
    rw [relativeKernelCost,peak_eq] at hl hu
    unfold f
    constructor <;> linarith
  change -s * ∑ l ∈ D, f l ≤ log (∏ l ∈ D, rho s (q l) (V l)) ∧
    log (∏ l ∈ D, rho s (q l) (V l)) ≤ -s * ∑ l ∈ D, f l + _
  rw [Real.log_prod fun _ _ => (rho_pos ..).ne', mul_sum]
  refine ⟨sum_le_sum fun l _ => (he l).1, (sum_le_sum (s := D)
    fun l _ => (he l).2).trans_eq ?_⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]

/-- Every tested mean is determined by the stated input patch. -/
def Reads (k : ℕ) {n : Axis → ℕ} (T : Finset (Edge (dilate k n))) (D : Finset (Edge n)) :=
  ∀ U U' : Config (dilate k n), (∀ l ∈ T, U l = U' l) →
    ∀ l ∈ D, (rectangle k n).center U l = (rectangle k n).center U' l

omit [∀ i, NeZero (n i)] in
theorem Reads.varies (he : Reads k T D) (hr : 0 ≤ r) (V : Config n)
    (U U' : Config (dilate k n)) (hh : ∀ l ∈ T, gap (U' l) (U l) ≤ r) :
    loss D V U' ≤ loss D V U + D.card * (2 * StarPaths.span k * r) := by
  let Y := pin T U' U
  have hm (l) (hl : l ∈ D) :
      ‖(rectangle k n).center U' l - (rectangle k n).center U l‖ ≤ StarPaths.span k * r := by
    rw [he U' Y (fun i hi => by simp [Y,pin,hi]) l hl]
    refine StarPaths.means fun p hp => StarPaths.path_diff ?_ hr _ _ hp
    intro i
    by_cases h : i ∈ T
    · simpa only [Y,pin,h,ite_true] using hh i h
    · simp [Y,pin,h,gap,hr]
  unfold loss
  rw [← sub_le_iff_le_add', ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun l hl => ?_
  let a := (rectangle k n).center U' l
  let b := (rectangle k n).center U l
  have hp : pairing (V l) b - pairing (V l) a ≤ StarPaths.span k * r := by
    rw [pairing,pairing,← inner_sub_right]
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [SU2WilsonCoordinates.norm_quaternion,one_mul,norm_sub_rev]
    exact hm l hl
  have hn : ‖a‖ - ‖b‖ ≤ StarPaths.span k * r := (norm_sub_norm_le a b).trans (hm l hl)
  change ‖a‖ - pairing (V l) a - (‖b‖ - pairing (V l) b) ≤ _
  linarith only [hn,hp]

variable {G : C(Config (dilate k n),ℝ)}

/-- The exact marginal integral. Only the joint prior on the inverse patch is used. -/
theorem Reads.integral (he : Reads k T D) (G : C(Config (dilate k n),ℝ)) (s : ℝ)
    (V : Config n) :
    partialMass D ((rectangle k n).output s G) V =
    ∫ U, partialMass T G U * restricted k n (fun _ => s) D (V,U) := by
  rw [← update_one,partialMass,average_update (A := 1) D _ G V (fun _ _ _ => rfl)]
  simp only [ContinuousMap.one_apply,mul_one]
  let F : C(Config (dilate k n), ℝ) :=
    ⟨fun U => restricted k n (fun _ => s) D (V,U),by fun_prop⟩
  have hl : WilsonLocalResponse.DependsOn T F := by
    intro U U' hu
    exact prod_congr rfl fun l h => congrArg (fun q => rho s q (V l)) (he U U' hu l h)
  change (∫ U, (G * F) U) = ∫ U, (partialMass T G * F) U
  rw [volume_pi,← WilsonPinnedIntegral.integral_average _ T (G*F),
    WilsonPinnedIntegral.average_mul_of_local _ _ G F hl]
  rfl

/-- Negative log marginal density in the common Wilson normalization. -/
def price (D : Finset (Edge n)) (W : C(Config n,ℝ)) (V : Config n) :=
  log (∫ U, W U) - log (partialMass D W V)

def error (k : ℕ) (s z r : ℝ) (d t : ℕ) :=
  z * t * r^2/2 + s * d * (2 * StarPaths.span k * r) + t * log (96/r^3)

set_option maxHeartbeats 800000 in
theorem Reads.trial (he : Reads k T D) (hs : 0 ≤ s)
    (hp : PairBound G z) (hg : ∀ U, 0 < G U) (hz : 0 ≤ z)
    (hr : 0 < r) (hu : r ≤ 1) (V : Config n) (U : Config (dilate k n)) :
    price D ((rectangle k n).output s G) V ≤
    price T G U + s * loss D V U + error k s z r D.card T.card := by
  let R (X : Config (dilate k n)) := restricted k n (fun _ => s) D (V,X)
  have hR : Continuous R := by unfold R; fun_prop
  have hmul : Continuous (fun X => X * U) := continuous_id.mul continuous_const
  let F : C(Config (dilate k n),ℝ) :=
    ⟨fun X => partialMass T G (X*U) * R (X*U), ((partialMass T G).continuous.mul hR).comp hmul⟩
  have hf (X) : 0 < F X := mul_pos (partial_pos T hg _) (restrict_pos ..)
  have heq : (∫ X, F X) = partialMass D ((rectangle k n).output s G) V := by
    rw [he.integral G s]
    exact integral_mul_right_eq_self (μ := volume) (fun X => partialMass T G X * R X) U
  let a := log (partialMass T G U) - z * T.card * r^2/2 -
    s * (loss D V U + D.card * (2 * StarPaths.span k * r))
  have hl (X : Config (dilate k n)) (hx : ∀ l ∈ T, gap (X l) 1 ≤ r) :
      -s * (loss D V U + D.card * (2 * StarPaths.span k * r)) ≤ log (R (X*U)) := by
    refine le_trans ?_ (log_rows hs D V (X*U)).1
    refine mul_le_mul_of_nonpos_left (he.varies hr.le V U _ ?_) (neg_nonpos.mpr hs)
    intro l h
    simpa only [one_mul,Pi.mul_apply] using
      (CenteredTileBound.right (X l) 1 (U l)).trans_le (hx l h)
  have h := pair_ball hr hu T F hf (a := a) (by
    intro X hx
    have hh := hp.ball hg hz T U X hx
    have h' := hl X⁻¹ (fun l h => by
      simpa only [inv_one,Pi.inv_apply] using
        (StarPaths.invert (X l) 1).trans_le (hx l h))
    simp only [F,ContinuousMap.coe_mk]
    rw [log_mul (partial_pos T hg _).ne' (restrict_pos ..).ne',
        log_mul (partial_pos T hg _).ne' (restrict_pos ..).ne']
    unfold a
    linarith only [hh,h',hl X hx])
  rw [heq] at h
  have hb := log_le_log (exp_pos _) h
  rw [log_exp] at hb
  unfold price
  rw [Block.partition]
  unfold error
  unfold a at hb
  linarith only [hb]

/-- A lower bound on every trial cost is a lower bound on the marginal
action up to the exact peak correction on the tested rows. -/
theorem Reads.envelope (he : Reads k T D) (hs : 0 ≤ s)
    (hg : ∀ U, 0 < G U) (V : Config n) {a : ℝ}
    (ha : ∀ U, a ≤ price T G U + s * loss D V U) :
    a - D.card * kernelCorrection s ≤ price D ((rectangle k n).output s G) V := by
  let c := log (∫ U, G U) - a + D.card * kernelCorrection s
  have hb (U) : partialMass T G U * restricted k n (fun _ => s) D (V,U) ≤ Real.exp c := by
    refine (log_le_iff_le_exp (mul_pos (partial_pos T hg U) (restrict_pos ..))).mp ?_
    rw [log_mul (partial_pos T hg _).ne' (restrict_pos ..).ne']
    have ht := ha U
    unfold price at ht
    unfold c
    linarith only [ht,(log_rows hs D V U).2]
  have hi : partialMass D ((rectangle k n).output s G) V ≤ Real.exp c := by
    rw [he.integral G s]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_continuous_fun volume (by fun_prop))
        (integrable_const (Real.exp c)) hb
  have hh := (log_le_iff_le_exp
    (partial_pos D ((rectangle k n).output_pos s G hg) V)).mpr hi
  unfold c at hh
  rw [price,Block.partition]
  linarith only [hh]

theorem Reads.minimum (he : Reads k T D) (hs : 0 ≤ s)
    (hp : PairBound G z) (hg : ∀ U, 0 < G U) (hz : 0 ≤ z)
    (hr : 0 < r) (hu : r ≤ 1) (V : Config n) :
    ∃ a : ℝ, IsLeast (Set.range fun U => price T G U + s * loss D V U) a ∧
      price D ((rectangle k n).output s G) V ∈
        Set.Icc (a - D.card * kernelCorrection s) (a + error k s z r D.card T.card) := by
  let f (U : Config (dilate k n)) := price T G U + s * loss D V U
  have hf : Continuous f := by
    have hl : Continuous (fun U : Config (dilate k n) => loss D V U) := by
      unfold loss pairing
      fun_prop
    have hm := (partialMass T G).continuous.log (fun U => (partial_pos T hg U).ne')
    exact (continuous_const.sub hm).add (continuous_const.mul hl)
  obtain ⟨U,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  have ht (X) : f U ≤ f X := hm (Set.mem_univ _)
  exact ⟨f U,⟨⟨U,rfl⟩,by rintro _ ⟨X,rfl⟩; exact ht X⟩,
    he.envelope hs hg V ht,he.trial hs hp hg hz hr hu V U⟩

open CenteredTileBound (point point_bij)

def ends (D : Finset (Edge n)) := D.image Prod.fst ∪ D.image Tree.tip

/-- All links with both endpoints in cells incident to the tested links.
Uses the actual rectangular cell projection, also across seams. -/
def patch (k : ℕ) {n : Axis → ℕ} [∀ i, NeZero (n i)] (D : Finset (Edge n)) :=
  kept {x : Box (dilate k n) | parent k n x ∉ ends D}

theorem reads_patch (k : ℕ) (D : Finset (Edge n)) : Reads k (patch k D) D := by
  intro U U' hu l hl
  refine center_eq (P := {x | x ∉ ends D}) (O := {x | parent k n x ∉ ends D})
    (fun _ h => h) (fun e h => hu e (mem_kept.mpr h)) ?_
  exact not_or.mpr ⟨fun h => h (mem_union_left _ (mem_image_of_mem Prod.fst hl)),
    fun h => h (mem_union_right _ (mem_image_of_mem Tree.tip hl))⟩

omit [∀ i, NeZero (n i)] in
theorem ends_card (D : Finset (Edge n)) : (ends D).card ≤ 2*D.card := by
  unfold ends
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq
    (two_mul _).symm)

omit [∀ i, NeZero (n i)] in
theorem links_card (D : Finset (Edge n)) : D.card ≤ (ends D).card * 4 := by
  have hh : D ⊆ ends D ×ˢ univ := fun l hl => mem_product.mpr
    ⟨mem_union_left _ (mem_image_of_mem Prod.fst hl), mem_univ _⟩
  apply (card_le_card hh).trans
  rw [card_product,card_univ,show Fintype.card Axis = 4 from Fintype.card_fin _]

/-- Count sites before iterating. Each new site lies in one parent cell. -/
theorem patch_ends (k : ℕ) (D : Finset (Edge n)) :
    (ends (patch k D)).card ≤ (ends D).card * (2*k+1)^4 := by
  let A := (ends D ×ˢ tile k).image (fun p => point k n p.1 p.2)
  have he (x : Box (dilate k n)) (hx : x ∈ ends (patch k D)) : parent k n x ∈ ends D := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact not_not.mp (not_or.mp (mem_kept.mp hl)).1
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact not_not.mp (not_or.mp (mem_kept.mp hl)).2
  have h : ends (patch k D) ⊆ A := by
    intro x hx
    have hh := he x hx
    obtain ⟨⟨y,z⟩,hz⟩ := (point_bij (n := n) k).surjective x
    change point k n y z = x at hz
    rw [← hz,parent_point y z.property] at hh
    exact mem_image.mpr ⟨(y,z.val), mem_product.mpr ⟨hh,z.property⟩, hz⟩
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_product,tile_card]

theorem patch_card (k : ℕ) (D : Finset (Edge n)) :
    (patch k D).card ≤ 8*(2*k+1)^4*D.card := by
  refine (links_card _).trans ((Nat.mul_le_mul_right 4 ((patch_ends k D).trans
    (Nat.mul_le_mul_right _ (ends_card D)))).trans_eq ?_)
  ring

/-- The probability density of the input given the observed output links.
This uses the full incoming field, with no restriction to a chart. -/
def backward (G : C(Config (dilate k n),ℝ)) (s : ℝ) (D : Finset (Edge n))
    (V : Config n) (U : Config (dilate k n)) :=
  G U * restricted k n (fun _ => s) D (V,U) /
    partialMass D ((rectangle k n).output s G) V

theorem backward_one (hg : ∀ U, 0 < G U) (s : ℝ) (D : Finset (Edge n)) (V : Config n) :
    (∫ U, backward G s D V U) = 1 := by
  have he := average_update (A := 1) D (fun _ => s) G V (fun _ _ _ => rfl)
  rw [update_one] at he
  simp only [ContinuousMap.one_apply,mul_one] at he
  unfold backward
  rw [integral_div,← he]
  exact div_self (partial_pos D ((rectangle k n).output_pos s G hg) V).ne'

/-- The full exponential moment of the local action difference.
The prior cancels only after projection onto the whole inverse stencil. -/
theorem Reads.backward_exponential (he : Reads k T D) (hs : 0 ≤ s)
    (hg : ∀ U, 0 < G U) (V : Config n) (a : ℝ) :
    (∫ U, backward G s D V U * Real.exp (price T G U + s * loss D V U - a)) ∈
      Set.Icc (Real.exp (price D ((rectangle k n).output s G) V - a))
        (Real.exp (price D ((rectangle k n).output s G) V - a + D.card * kernelCorrection s)) := by
  let H := (rectangle k n).output s G
  let q := partialMass D H V
  have hq : 0 < q := partial_pos D ((rectangle k n).output_pos s G hg) V
  let F : C(Config (dilate k n),ℝ) :=
    ⟨fun U => restricted k n (fun _ => s) D (V,U) / q *
       Real.exp (price T G U + s * loss D V U - a), by
      have hh : Continuous (fun U => price T G U) :=
        continuous_const.sub ((partialMass T G).continuous.log (fun U => (partial_pos T hg U).ne'))
      have hl : Continuous (fun U : Config (dilate k n) => loss D V U) := by unfold loss pairing; fun_prop
      fun_prop⟩
  have hl : WilsonLocalResponse.DependsOn T F := by
    intro U U' hu
    have hr : restricted k n (fun _ => s) D (V,U) =
        restricted k n (fun _ => s) D (V,U') :=
      prod_congr rfl fun l h => congrArg (fun q => rho s q (V l)) (he U U' hu l h)
    have ht : loss D V U = loss D V U' := sum_congr rfl fun l h => by rw [he U U' hu l h]
    simp only [F,ContinuousMap.coe_mk,hr,ht,price,partialMass,average_local volume T G U U' hu]
  have hi : (∫ U, backward G s D V U * Real.exp (price T G U + s * loss D V U - a)) =
      ∫ U, (partialMass T G * F) U := by
    rw [partialMass,← WilsonPinnedIntegral.average_mul_of_local _ _ G F hl, volume_pi,
      WilsonPinnedIntegral.integral_average]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    simp only [backward,ContinuousMap.mul_apply,F,ContinuousMap.coe_mk,q,H]
    ring
  let c := price D H V - a
  let d := D.card * kernelCorrection s
  have hb (U) : Real.exp c ≤ (partialMass T G * F) U ∧
      (partialMass T G * F) U ≤ Real.exp (c+d) := by
    have hr := restrict_pos (fun _ => s) D (V,U)
    have hm := partial_pos T hg U
    have hp : 0 < (partialMass T G * F) U :=
      mul_pos hm (mul_pos (div_pos hr hq) (exp_pos _))
    rw [← log_le_log_iff (exp_pos c) hp,← log_le_log_iff hp (exp_pos _),log_exp,log_exp]
    simp only [F,ContinuousMap.mul_apply,ContinuousMap.coe_mk]
    rw [log_mul hm.ne' (mul_pos (div_pos hr hq) (exp_pos _)).ne',
      log_mul (div_pos hr hq).ne' (exp_pos _).ne',log_exp,log_div hr.ne' hq.ne']
    have hc : price D H V = log (∫ U, G U) - log q := by rw [price]; unfold H; rw [Block.partition]
    simp only [c,d,hc]
    unfold price
    obtain ⟨h₁,h₂⟩ := log_rows hs D V U
    constructor <;> linarith only [h₁,h₂]
  rw [hi]
  have hj := integrable_continuous_fun volume (partialMass T G * F).continuous
  constructor
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const (Real.exp c)) hj (fun U => (hb U).1)
  · simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hj (integrable_const (Real.exp (c+d))) (fun U => (hb U).2)
/-- One actual step after an arbitrary finite history. Both errors use
only the observed links, their inverse patch and two local precisions. -/
theorem generated (β : ℝ) (p : Schedule) (hp : 0 ≤ patchPrice β p)
    (k : ℕ) (hs : 0 ≤ s) (hr : 0 < r) (hu : r ≤ 1) (D : Finset (Edge n)) (V : Config n) :
    ∃ a : ℝ, IsLeast (Set.range fun U : Config (dilate k n) =>
        price (patch k D) (evolve β (dilate k n) p) U + s * loss D V U) a ∧
      price D (evolve β n ((k,s)::p)) V ∈ Set.Icc (a - D.card * kernelCorrection s)
        (a + error k s (patchPrice β p) r D.card (patch k D).card) ∧
      (∫ U, backward (evolve β (dilate k n) p) s D V U *
        Real.exp (price (patch k D) (evolve β (dilate k n) p) U + s * loss D V U - a)) ≤
        Real.exp (error k s (patchPrice β p) r D.card (patch k D).card +
          D.card * kernelCorrection s) := by
  rw [evolve]
  have he := reads_patch k D
  have hw := evolve_pos β (dilate k n) p
  obtain ⟨a,ha,hb⟩ := he.minimum hs (pair_history hp) hw hp hr hu V
  exact ⟨a,ha,hb,(he.backward_exponential hs hw V a).2.trans
    (exp_le_exp.mpr (add_le_add_left (by linarith only [hb.2]) _))⟩

end MarginalAction
end SU2CenteredBlock.HaarVolume
end Mettapedia.QuantumTheory.YangMills
