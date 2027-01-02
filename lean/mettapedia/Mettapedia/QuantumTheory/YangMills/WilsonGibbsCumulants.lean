/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallFieldSpatial
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse

/-!
# Connected moments of finite-range conditional Gibbs laws

Exact conditional factorization gives finite propagation of supports under
heat-bath updates. A variance contraction by exp(-gamma) then gives covariance
decay across arbitrary finite unions of metric balls. The same argument and
connected-moment identities yield third-cumulant decay in the three-point
minimum spanning-tree length, and fourth-cumulant decay in a rooted spanning
star. Overlapping and coincident supports are included.

For interaction range r, the respective decay rates are gamma/(8*r),
gamma/(16*r) and gamma/(48*r). The third and fourth prefactors are
3 exp(gamma/2) and 22 exp(gamma/2), multiplied by the separate mark budgets.
The fourth-cut proof uses all four singleton cuts and all three pair cuts.

The final identities differentiate normalized covariances and third cumulants
along an actual extensive exponential perturbation. They retain the exact
normalizing partition function. No high-temperature expansion or replacement
of the integration law is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open MeasureTheory Finset
open scoped Classical Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.Spatial.FiniteRangeGibbs
open _root_.ProbabilityTheory
open Mettapedia.ProbabilityTheory.ConditionalMoments
open WilsonLocalResponse
variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [PseudoMetricSpace X]
  [DecidableEq ι] [DecidableEq κ]
variable (R : FiniteRangeGibbs ι κ X)

def patch (radius : ℝ) (S : Finset X) : Finset ι := S.biUnion (R.ball radius)
omit [DecidableEq κ] in
lemma mem_patch (radius : ℝ) (S : Finset X) (i : ι) :
    i∈R.patch radius S ↔ ∃x∈S,dist x (R.position i)≤radius :=by
  simp [patch,mem_ball]
omit [DecidableEq κ] in
lemma ball_subset_patch (radius : ℝ) {S : Finset X} {x : X} (hx : x∈S) :
    R.ball radius x⊆R.patch radius S :=by
  intro i hi
  exact (R.mem_patch _ _ _).mpr ⟨x,hx,(R.mem_ball _ _ _).mp hi⟩
omit [DecidableEq κ] in
@[simp] lemma patch_singleton (radius : ℝ) (x : X) : R.patch radius {x}=R.ball radius x :=by
  simp [patch]
omit [DecidableEq κ] in
lemma patch_disjoint (r s δ : ℝ) (S T : Finset X) (hrs : r+s<δ)
    (hsep : ∀x∈S,∀y∈T,δ≤dist x y) : Disjoint (R.patch r S) (R.patch s T) :=by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,hx,hxi⟩:=(R.mem_patch _ _ _).mp hi
  obtain ⟨y,hy,hyi⟩:=(R.mem_patch _ _ _).mp hj
  have ht:=dist_triangle x (R.position i) y
  rw [dist_comm (R.position i) y] at ht
  linarith [hsep x hx y hy]
lemma project_patch (hR : R.Locality) (c : κ) (radius : ℝ) (S : Finset X)
    (F : C(R.Field,ℝ)) (hF : DependsOn (R.patch radius S) F) :
    DependsOn (R.patch (radius+R.range) S) (R.project c F) :=by
  apply R.project_dependsOn hR c (R.patch radius S) (R.patch (radius+R.range) S) _ F hF
  intro i hi j hij
  obtain ⟨x,hx,hxi⟩:=(R.mem_patch _ _ _).mp hi
  exact (R.mem_patch _ _ _).mpr ⟨x,hx,(dist_triangle _ _ _).trans (add_le_add hxi hij)⟩
lemma heatBath_patch (hR : R.Locality) (radius : ℝ) (S : Finset X)
    (F : C(R.Field,ℝ)) (hF : DependsOn (R.patch radius S) F) :
    DependsOn (R.patch (radius+R.range) S) (R.heatBath F) :=by
  intro b b' hbb'
  simp only [heatBath,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul]
  refine congrArg (fun x : ℝ => (Fintype.card κ : ℝ)⁻¹ * x) ?_
  apply Finset.sum_congr rfl
  intro c _
  exact R.project_patch hR c radius S F hF b b' hbb'
lemma heatBath_iterate_patch (hR : R.Locality) (radius : ℝ) (S : Finset X)
    (F : C(R.Field,ℝ)) (hF : DependsOn (R.patch radius S) F) (j : ℕ) :
    DependsOn (R.patch (radius+j*R.range) S) (R.heatBath^[j] F) :=by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h:=R.heatBath_patch hR (radius+j*R.range) S _ ih
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using h
lemma covariance_iterate_patch (hR : R.Locality) (r s δ : ℝ) (S T : Finset X)
    (F G : C(R.Field,ℝ)) (hF : DependsOn (R.patch r S) F) (hG : DependsOn (R.patch s T) G)
    (hsep : ∀x∈S,∀y∈T,δ≤dist x y) (j : ℕ) (hj : ∀ i : ℕ, i < j → r + i * R.range + s < δ) :
    covariance F G R.law=covariance (R.heatBath^[j] F) G R.law :=by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (ih (fun i hi=>hj i (Nat.lt_trans hi (Nat.lt_succ_self _)))).trans
      (R.covariance_heatBath_of_disjoint hR _ _
        (R.patch_disjoint _ _ δ S T (hj j (Nat.lt_succ_self _)) hsep) _ G
        (R.heatBath_iterate_patch hR r S F hF j) hG)

theorem covariance_patch_cut (hR : R.Locality) (γ : ℝ) (hγ : 0<γ)
    (hV : ∀F : C(R.Field,ℝ),variance (R.heatBath F) R.law≤Real.exp (-γ)*variance F R.law)
    (S T : Finset X) {δ : ℝ} (hδ : 0≤δ) (hsep : ∀x∈S,∀y∈T,δ≤dist x y)
    (F G : C(R.Field,ℝ)) (hF : DependsOn (R.patch R.range S) F)
    (hG : DependsOn (R.patch R.range T) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hVF : variance F R.law≤A)
    (hVG : variance G R.law≤B) :
    |covariance F G R.law|≤Real.sqrt (A*B)*Real.exp (γ/2)*Real.exp (-(γ/(8*R.range))*δ) :=by
  have := R.probability
  have hr0:=R.range_pos
  let j : ℕ:=⌊δ/(4*R.range)⌋₊
  have hj : (j:ℝ)≤δ/(4*R.range):=Nat.floor_le (by positivity)
  have hj' : δ/(4*R.range)<(j:ℝ)+1:=Nat.lt_floor_add_one _
  have hearly:=R.covariance_iterate_patch hR R.range R.range δ S T F G hF hG hsep j
    (by
      intro i hi
      have hi' : (i:ℝ)+1≤j:=by exact_mod_cast Nat.succ_le_of_lt hi
      have hi0 : (0:ℝ)≤(i:ℝ):=by positivity
      have hjd : (j:ℝ)*(4*R.range)≤δ:=(le_div_iff₀ (by positivity)).mp hj
      have hmul:=mul_le_mul_of_nonneg_right hi' R.range_pos.le
      nlinarith [mul_nonneg hi0 R.range_pos.le])
  have hv:=R.variance_iterate γ hV F j
  have hv' : variance (R.heatBath^[j] F) R.law≤Real.exp (-(γ*j))*A :=by
    apply hv.trans
    simpa only [neg_mul] using mul_le_mul_of_nonneg_left hVF (Real.exp_nonneg (-γ*j))
  have hc:=covariance_sq_le_variance_mul (R.memLp (R.heatBath^[j] F) 2) (R.memLp G 2)
  have hp:=mul_le_mul hv' hVG (variance_nonneg G R.law) (mul_nonneg (Real.exp_nonneg _) hA)
  have he : (Real.sqrt (A*B)*Real.exp (-(γ*j)/2))^2=Real.exp (-(γ*j))*A*B :=by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hA hB),←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-(γ*j)/2)=-(γ*j) by ring]
    ring
  have hb : |covariance (R.heatBath^[j] F) G R.law|≤Real.sqrt (A*B)*Real.exp (-(γ*j)/2) :=by
    have hz : 0≤Real.sqrt (A*B)*Real.exp (-(γ*j)/2):=by positivity
    nlinarith [sq_abs (covariance (R.heatBath^[j] F) G R.law),abs_nonneg (covariance (R.heatBath^[j] F) G R.law)]
  rw [hearly]
  apply hb.trans
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  have hjd : δ<((j:ℝ)+1)*(4*R.range):=(div_lt_iff₀ (by positivity)).mp hj'
  have hm:=mul_le_mul_of_nonneg_left hjd.le hγ.le
  apply (mul_le_mul_iff_right₀ (show 0<8*R.range by positivity)).mp
  field_simp [ne_of_gt R.range_pos]
  nlinarith

omit [DecidableEq ι] [DecidableEq κ] in
lemma covariance_unit (F G : C(R.Field,ℝ)) :
    WilsonBlockElimination.covariance R.law 1 F G=covariance F G R.law :=by
  have := R.probability
  rw [covariance_eq_sub (R.memLp F 2) (R.memLp G 2)]
  simp [WilsonBlockElimination.covariance,WilsonBlockElimination.expectation]

theorem covariance_patch_bounded (hR : R.Locality) (γ : ℝ) (hγ : 0<γ)
    (hV : ∀F : C(R.Field,ℝ),variance (R.heatBath F) R.law≤Real.exp (-γ)*variance F R.law)
    (S T : Finset X) {δ : ℝ} (hδ : 0≤δ) (hsep : ∀x∈S,∀y∈T,δ≤dist x y)
    (F G : C(R.Field,ℝ)) (hFdep : DependsOn (R.patch R.range S) F)
    (hGdep : DependsOn (R.patch R.range T) G)
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hF : ∀x,|F x|≤A) (hG : ∀x,|G x|≤B) :
    |WilsonBlockElimination.covariance R.law 1 F G|≤A*B*Real.exp (γ/2)*Real.exp (-(γ/(8*R.range))*δ) :=by
  have := R.probability
  have hv {U : C(R.Field,ℝ)} {b : ℝ} (hU : ∀x,|U x|≤b) : variance U R.law≤b^2 :=by
    have h:=variance_le_sq_of_bounded (ae_of_all R.law (fun x=>abs_le.mp (hU x))) U.continuous.aemeasurable
    simpa only [sub_neg_eq_add,add_self_div_two] using h
  rw [R.covariance_unit]
  have h:=R.covariance_patch_cut hR γ hγ hV S T hδ hsep F G hFdep hGdep
    (sq_nonneg A) (sq_nonneg B) (hv hF) (hv hG)
  simpa only [←mul_pow,Real.sqrt_sq (mul_nonneg hA hB)] using h

open WilsonBlockElimination hiding covariance
open WilsonBoundaryResponse

theorem thirdCumulant_cut (hR : R.Locality) (γ : ℝ) (hγ : 0 < γ)
    (hV : ∀ F : C(R.Field, ℝ), variance (R.heatBath F) R.law ≤
      Real.exp (-γ) * variance F R.law)
    (l m k : X) (F G H : C(R.Field, ℝ))
    (hFdep : DependsOn (R.ball R.range l) F)
    (hGdep : DependsOn (R.ball R.range m) G)
    (hHdep : DependsOn (R.ball R.range k) H)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B) (hH : ∀ x, |H x| ≤ C) :
    |thirdCumulant R.law 1 F G H| ≤
      3 * A * B * C * Real.exp (γ / 2) *
        Real.exp (-(γ / (8 * R.range)) * min (dist l m) (dist l k)) := by
  have := R.probability
  have hsep : ∀ x ∈ ({l} : Finset X), ∀ y ∈ ({m, k} : Finset X),
      min (dist l m) (dist l k) ≤ dist x y := by
    intro x hx y hy
    simp only [mem_singleton] at hx
    subst x
    rcases (show y = m ∨ y = k by simpa using hy) with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hG' := hGdep.mono (R.ball_subset_patch R.range (show m ∈ ({m, k} : Finset X) by simp))
  have hH' := hHdep.mono (R.ball_subset_patch R.range (show k ∈ ({m, k} : Finset X) by simp))
  have hF' : DependsOn (R.patch R.range {l}) F := by simpa using hFdep
  have hGH := R.covariance_patch_bounded hR γ hγ hV {l} {m, k}
    (le_min dist_nonneg dist_nonneg) hsep F (G * H) hF' (hG'.mul hH') hA
    (mul_nonneg hB hC) hF (fun x ↦ by
      rw [ContinuousMap.mul_apply, abs_mul]
      exact mul_le_mul (hG x) (hH x) (abs_nonneg _) hB)
  have hFG := R.covariance_patch_bounded hR γ hγ hV {l} {m, k}
    (le_min dist_nonneg dist_nonneg) hsep F G hF' hG' hA hB hF hG
  have hFH := R.covariance_patch_bounded hR γ hγ hV {l} {m, k}
    (le_min dist_nonneg dist_nonneg) hsep F H hF' hH' hA hC hF hH
  have hEG := abs_expectation_le R.law 1 G (by intro x; norm_num) hG
  have hEH := abs_expectation_le R.law 1 H (by intro x; norm_num) hH
  rw [thirdCumulant_eq_covariances]
  have ht (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| := by
    linarith [abs_sub (x - y) z, abs_sub x y]
  apply (ht _ _ _).trans
  simp only [abs_mul]
  apply (add_le_add (add_le_add hGH (mul_le_mul hEG hFH (abs_nonneg _) hB))
    (mul_le_mul hEH hFG (abs_nonneg _) hC)).trans_eq
  ring

theorem thirdCumulant_tree (hR : R.Locality) (γ : ℝ) (hγ : 0 < γ)
    (hV : ∀ F : C(R.Field, ℝ), variance (R.heatBath F) R.law ≤
      Real.exp (-γ) * variance F R.law)
    (l m k : X) (F G H : C(R.Field, ℝ))
    (hFdep : DependsOn (R.ball R.range l) F)
    (hGdep : DependsOn (R.ball R.range m) G)
    (hHdep : DependsOn (R.ball R.range k) H)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B) (hH : ∀ x, |H x| ≤ C) :
    |thirdCumulant R.law 1 F G H| ≤
      3 * A * B * C * Real.exp (γ / 2) *
        Real.exp (-(γ / (16 * R.range)) * threeTreeLength l m k) := by
  have := R.probability
  have hr := R.range_pos
  have hex (δ : ℝ) (hδ : threeTreeLength l m k ≤ 2 * δ) :
      3 * A * B * C * Real.exp (γ / 2) * Real.exp (-(γ / (8 * R.range)) * δ) ≤
        3 * A * B * C * Real.exp (γ / 2) *
          Real.exp (-(γ / (16 * R.range)) * threeTreeLength l m k) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hδ (show 0 ≤ γ / (16 * R.range) by positivity)
    have he : γ / (8 * R.range) = 2 * (γ / (16 * R.range)) := by ring
    rw [he]
    nlinarith
  rcases threeTreeLength_cut l m k with h | h | h
  · exact (R.thirdCumulant_cut hR γ hγ hV l m k F G H hFdep hGdep hHdep
      hA hB hC hF hG hH).trans (hex _ h)
  · rw [thirdCumulant_rotate]
    have hc := R.thirdCumulant_cut hR γ hγ hV m k l G H F hGdep hHdep hFdep
      hB hC hA hG hH hF
    have he : 3 * B * C * A = 3 * A * B * C := by ring
    rw [he] at hc
    exact hc.trans (hex _ h)
  · rw [thirdCumulant_rotate, thirdCumulant_rotate]
    have hc := R.thirdCumulant_cut hR γ hγ hV k l m H F G hHdep hFdep hGdep
      hC hA hB hH hF hG
    have he : 3 * C * A * B = 3 * A * B * C := by ring
    rw [he] at hc
    exact hc.trans (hex _ h)

/-- Four-point decay from the same finite-range conditional variance contraction. -/
theorem fourthCumulant_star (hR : R.Locality) (γ : ℝ) (hγ : 0 < γ)
    (hVcontract : ∀ F : C(R.Field, ℝ), variance (R.heatBath F) R.law ≤
      Real.exp (-γ) * variance F R.law)
    (l m k j : X) (F G H K : C(R.Field, ℝ)) (B : ℝ) (hB : 0 ≤ B)
    (hFl : DependsOn (R.ball R.range l) F) (hGm : DependsOn (R.ball R.range m) G)
    (hHk : DependsOn (R.ball R.range k) H) (hKj : DependsOn (R.ball R.range j) K)
    (hF : ∀ x, |F x| ≤ B) (hG : ∀ x, |G x| ≤ B)
    (hH : ∀ x, |H x| ≤ B) (hK : ∀ x, |K x| ≤ B) :
    |fourthCumulant R.law 1 F G H K| ≤ 22 * B^4 * Real.exp (γ / 2) *
      Real.exp (-((γ / (8 * R.range)) / 6) * fourStarLength l m k j) := by
  have := R.probability
  let μ := R.law
  let W : C(R.Field, ℝ) := 1
  let u := γ / (8 * R.range)
  have hu : 0 < u := by dsimp [u]; positivity [R.range_pos]
  let Q := Real.exp (γ / 2)
  have hW : ∀ x, 0 < W x := by intro x; norm_num [W]
  have hC (δ : ℝ) : 0 ≤ Q * Real.exp (-u*δ) := by
    dsimp [Q]; positivity
  have hcenter {S : Finset ι} {A : C(R.Field, ℝ)}
      (hA : WilsonLocalResponse.DependsOn S A) : WilsonLocalResponse.DependsOn S (centered μ W A) := by
    intro U V h
    simp only [centered, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    rw [hA U V h]
  have hpairBound (A D : C(R.Field, ℝ))
      (hA : ∀ v, |A v| ≤ B) (hD : ∀ v, |D v| ≤ B) :
      ∀ v, |(centered μ W A * centered μ W D) v| ≤ 4*B^2 := by
    intro v
    simp only [ContinuousMap.mul_apply, abs_mul]
    calc
      _ ≤ (2*B)*(2*B) := mul_le_mul (abs_centered_le μ W A hW hA v)
        (abs_centered_le μ W D hW hD v) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have htripleBound (A D V : C(R.Field, ℝ))
      (hA : ∀ v, |A v| ≤ B) (hD : ∀ v, |D v| ≤ B) (hV : ∀ v, |V v| ≤ B) :
      ∀ v, |(centered μ W A * centered μ W D * centered μ W V) v| ≤ 8*B^3 := by
    intro v
    rw [ContinuousMap.mul_apply, abs_mul]
    calc
      _ ≤ (4*B^2)*(2*B) := mul_le_mul (hpairBound A D hA hD v)
        (abs_centered_le μ W V hW hV v) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hcov (A D : Finset X) (δ : ℝ) (hδ0 : 0 ≤ δ)
      (hδ : ∀ x ∈ A, ∀ y ∈ D, δ ≤ dist x y)
      (U V : C(R.Field, ℝ)) (CU CV : ℝ) (hCU : 0 ≤ CU) (hCV : 0 ≤ CV)
      (hUdep : DependsOn (R.patch R.range A) U) (hVdep : DependsOn (R.patch R.range D) V)
      (hU : ∀ v, |U v| ≤ CU) (hV : ∀ v, |V v| ≤ CV) :
      |WilsonBlockElimination.covariance μ W U V| ≤ CU*CV*(Q*Real.exp (-u*δ)) := by
    exact (R.covariance_patch_bounded hR γ hγ hVcontract A D hδ0 hδ U V hUdep hVdep
      hCU hCV hU hV).trans_eq (by dsimp [μ, W, Q, u]; ring)
  have hsingle (l m k j : X) (F G H K : C(R.Field, ℝ))
      (hFl : DependsOn (R.ball R.range l) F) (hGm : DependsOn (R.ball R.range m) G)
      (hHk : DependsOn (R.ball R.range k) H) (hKj : DependsOn (R.ball R.range j) K)
      (hF : ∀ v, |F v| ≤ B) (hG : ∀ v, |G v| ≤ B)
      (hH : ∀ v, |H v| ≤ B) (hK : ∀ v, |K v| ≤ B) :
      |fourthCumulant μ W F G H K| ≤ 22*B^4*Q*
        Real.exp (-u * min (dist l m) (min (dist l k) (dist l j))) := by
    let δ := min (dist l m) (min (dist l k) (dist l j))
    have hd : ∀ x ∈ ({l} : Finset (X)), ∀ y ∈ ({m,k,j} : Finset (X)), δ ≤ dist x y := by
      intro x hx y hy
      rcases mem_singleton.mp hx with rfl
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hFdep : DependsOn (R.patch R.range {l}) F := hFl.mono (R.ball_subset_patch R.range (by simp))
    have hGdep : DependsOn (R.patch R.range {m,k,j}) G := hGm.mono (R.ball_subset_patch R.range (by simp))
    have hHdep : DependsOn (R.patch R.range {m,k,j}) H := hHk.mono (R.ball_subset_patch R.range (by simp))
    have hKdep : DependsOn (R.patch R.range {m,k,j}) K := hKj.mono (R.ball_subset_patch R.range (by simp))
    have hc' := hcov {l} {m,k,j} δ (by dsimp [δ]; positivity) hd
    have hmain := hc' (centered μ W F) (centered μ W G * centered μ W H * centered μ W K)
      (2*B) (8*B^3) (by positivity) (by positivity) (hcenter hFdep)
      (((hcenter hGdep).mul (hcenter hHdep)).mul (hcenter hKdep))
      (abs_centered_le μ W F hW hF) (htripleBound G H K hG hH hK)
    have hFG := hc' F G B B hB hB hFdep hGdep hF hG
    have hFH := hc' F H B B hB hB hFdep hHdep hF hH
    have hFK := hc' F K B B hB hB hFdep hKdep hF hK
    have h := abs_fourthCumulant_le_singleton_cut μ W F G H K hW hB (hC δ)
      hF hG hH hK (hmain.trans_eq (by ring))
      (hFG.trans_eq (by ring)) (hFH.trans_eq (by ring)) (hFK.trans_eq (by ring))
    exact h.trans_eq (by dsimp [δ]; ring)
  have hpair (l m k j : X) (F G H K : C(R.Field, ℝ))
      (hFl : DependsOn (R.ball R.range l) F) (hGm : DependsOn (R.ball R.range m) G)
      (hHk : DependsOn (R.ball R.range k) H) (hKj : DependsOn (R.ball R.range j) K)
      (hF : ∀ v, |F v| ≤ B) (hG : ∀ v, |G v| ≤ B)
      (hH : ∀ v, |H v| ≤ B) (hK : ∀ v, |K v| ≤ B) :
      |fourthCumulant μ W F G H K| ≤ 22*B^4*Q*
        Real.exp (-u * min (dist l k) (min (dist l j) (min (dist m k) (dist m j)))) := by
    let δ := min (dist l k) (min (dist l j) (min (dist m k) (dist m j)))
    have hd : ∀ x ∈ ({l,m} : Finset (X)), ∀ y ∈ ({k,j} : Finset (X)), δ ≤ dist x y := by
      intro x hx y hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hFdep : DependsOn (R.patch R.range {l,m}) F := hFl.mono (R.ball_subset_patch R.range (by simp))
    have hGdep : DependsOn (R.patch R.range {l,m}) G := hGm.mono (R.ball_subset_patch R.range (by simp))
    have hHdep : DependsOn (R.patch R.range {k,j}) H := hHk.mono (R.ball_subset_patch R.range (by simp))
    have hKdep : DependsOn (R.patch R.range {k,j}) K := hKj.mono (R.ball_subset_patch R.range (by simp))
    have hc' := hcov {l,m} {k,j} δ (by dsimp [δ]; positivity) hd
    have hmain := hc' (centered μ W F * centered μ W G) (centered μ W H * centered μ W K)
      (4*B^2) (4*B^2) (by positivity) (by positivity)
      ((hcenter hFdep).mul (hcenter hGdep)) ((hcenter hHdep).mul (hcenter hKdep))
      (hpairBound F G hF hG) (hpairBound H K hH hK)
    have hFH := hc' F H B B hB hB hFdep hHdep hF hH
    have hFK := hc' F K B B hB hB hFdep hKdep hF hK
    have h := abs_fourthCumulant_le_pair_cut μ W F G H K hW hB (hC δ)
      hF hG hH hK (hmain.trans_eq (by ring))
      (hFH.trans_eq (by ring)) (hFK.trans_eq (by ring))
    exact h.trans_eq (by dsimp [δ]; ring)
  have h0 := hsingle l m k j F G H K hFl hGm hHk hKj hF hG hH hK
  have h1 := hsingle m k j l G H K F hGm hHk hKj hFl hG hH hK hF
  have h2 := hsingle k j l m H K F G hHk hKj hFl hGm hH hK hF hG
  have h3 := hsingle j l m k K F G H hKj hFl hGm hHk hK hF hG hH
  have h01 := hpair l m k j F G H K hFl hGm hHk hKj hF hG hH hK
  have h02 := hpair l k m j F H G K hFl hHk hGm hKj hF hH hG hK
  have h03 := hpair l j m k F K G H hFl hKj hGm hHk hF hK hG hH
  rw [← fourthCumulant_rotate] at h1
  rw [← fourthCumulant_rotate, ← fourthCumulant_rotate] at h2
  rw [← fourthCumulant_rotate, ← fourthCumulant_rotate, ← fourthCumulant_rotate] at h3
  rw [← fourthCumulant_swap_middle] at h02
  rw [fourthCumulant_swap_middle, fourthCumulant_swap_last] at h03
  simp only [dist_comm m l, dist_comm k l, dist_comm k m, dist_comm j l,
    dist_comm j m, dist_comm j k] at h1 h2 h3 h02 h03
  have hmax (a b : ℝ)
      (ha : |fourthCumulant μ W F G H K| ≤ 22*B^4*Q*Real.exp (-u*a))
      (hb : |fourthCumulant μ W F G H K| ≤ 22*B^4*Q*Real.exp (-u*b)) :
      |fourthCumulant μ W F G H K| ≤ 22*B^4*Q*Real.exp (-u*max a b) := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using hb
    · simpa only [max_eq_left h] using ha
  have hcut : |fourthCumulant μ W F G H K| ≤ 22*B^4*Q*Real.exp (-u*fourCutRadius l m k j) := by
    unfold fourCutRadius
    refine hmax _ _ h0 (hmax _ _ ?_ (hmax _ _ ?_ (hmax _ _ ?_ (hmax _ _ h01 (hmax _ _ ?_ ?_)))))
    · simpa only [min_comm, min_left_comm, min_assoc] using h1
    · simpa only [min_comm, min_left_comm, min_assoc] using h2
    · exact h3
    · simpa only [min_comm, min_left_comm, min_assoc] using h02
    · simpa only [min_comm, min_left_comm, min_assoc] using h03
  refine hcut.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by dsimp [Q]; positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hu.le (sub_nonneg.mpr (fourStarLength_le_six_cutRadius l m k j))]

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.Spatial.FiniteRangeGibbs

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
lemma thirdCumulant_sum_right {ι : Type*} (W F G : C(X, ℝ)) (s : Finset ι) (H : ι → C(X, ℝ)) :
    thirdCumulant μ W F G (∑ i ∈ s, H i) = ∑ i ∈ s, thirdCumulant μ W F G (H i) := by
  simp only [thirdCumulant, thirdMoment, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    expectation_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

lemma expectation_unit_normalizedLaw (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) (F : C(X, ℝ)) :
    expectation (normalizedLaw μ W) 1 F = expectation μ W F := by
  have := isProbabilityMeasure_normalizedLaw μ W hW
  simpa [expectation] using integral_normalizedLaw μ W hW F
lemma thirdCumulant_unit_normalizedLaw (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) (F G H : C(X, ℝ)) :
    thirdCumulant (normalizedLaw μ W) 1 F G H = thirdCumulant μ W F G H := by
  simp only [thirdCumulant, thirdMoment, expectation_unit_normalizedLaw μ W hW]

/-- A genuine normalized covariance derivative along an extensive action perturbation. -/
def interpolationWeight (H T : C(X, ℝ)) (t : ℝ) : C(X, ℝ) :=
  ⟨fun x => Real.exp (-(H x + t * T x)), by fun_prop⟩
omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma interpolationWeight_pos (H T : C(X, ℝ)) (t : ℝ) (x : X) :
    0 < interpolationWeight H T t x := Real.exp_pos _
lemma hasDerivAt_interpolated_covariance (H T F G : C(X, ℝ)) (t : ℝ) :
    HasDerivAt (fun s => covariance μ (interpolationWeight H T s) F G)
      (-thirdCumulant μ (interpolationWeight H T t) F G T) t := by
  have := nonempty_of_isProbabilityMeasure μ
  have hz : Continuous (fun p : ℝ × X => (0 : C(X, ℝ)) p.2) := continuous_const
  have hw : Continuous (fun p : ℝ × X => interpolationWeight H T p.1 p.2) := by
    simp only [interpolationWeight, ContinuousMap.coe_mk]
    fun_prop
  have hd (s : ℝ) (x : X) : HasDerivAt (fun t => interpolationWeight H T t x)
      (-(1 : ℝ) * (interpolationWeight H T s x * T x)) s := by
    convert (((hasDerivAt_const s (H x)).add ((hasDerivAt_id s).mul_const (T x))).neg.exp) using 1 <;>
      simp [interpolationWeight]
  have h := WilsonBoundaryResponse.hasDerivAt_covariance μ 1 (interpolationWeight H T)
    (fun _ => T) (fun _ => F) (fun _ => G) (fun _ => 0) (fun _ => 0)
    hw (T.continuous.comp continuous_snd) (F.continuous.comp continuous_snd)
    (G.continuous.comp continuous_snd) hz hz hd
    (fun s x => hasDerivAt_const s (F x)) (fun s x => hasDerivAt_const s (G x)) t
    (interpolationWeight_pos H T t)
  simpa only [covariance, zero_mul, mul_zero, expectation_zero, sub_zero,
    zero_add, add_zero, one_mul, zero_sub] using h
end Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
lemma fourthCumulant_smul (W F G H K : C(X, ℝ)) (a b c d : ℝ) :
    fourthCumulant μ W (a • F) (b • G) (c • H) (d • K) =
      a*b*c*d*fourthCumulant μ W F G H K := by
  let P := expectationLinear μ W
  change fourthMoment P (a • F) (b • G) (c • H) (d • K) = a*b*c*d*fourthMoment P F G H K
  simp only [fourthMoment, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, nsmul_eq_mul]
  ring
end Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.Spatial.FiniteRangeGibbs
open _root_.ProbabilityTheory WilsonLocalResponse WilsonBlockElimination WilsonBoundaryResponse
variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [PseudoMetricSpace X]
  [DecidableEq ι] [DecidableEq κ] (R : FiniteRangeGibbs ι κ X)
lemma fourthCumulant_star_budgets (hR : R.Locality) (γ : ℝ) (hγ : 0 < γ)
    (hV : ∀ F : C(R.Field, ℝ), variance (R.heatBath F) R.law ≤ Real.exp (-γ) * variance F R.law)
    (l m k j : X) (F G H K : C(R.Field, ℝ))
    (hFl : DependsOn (R.ball R.range l) F) (hGm : DependsOn (R.ball R.range m) G)
    (hHk : DependsOn (R.ball R.range k) H) (hKj : DependsOn (R.ball R.range j) K)
    {A B C D : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hF : ∀ x, |F x| ≤ A) (hG : ∀ x, |G x| ≤ B)
    (hH : ∀ x, |H x| ≤ C) (hK : ∀ x, |K x| ≤ D) :
    |fourthCumulant R.law 1 F G H K| ≤ 22 * A * B * C * D * Real.exp (γ / 2) *
      Real.exp (-((γ / (8 * R.range)) / 6) * fourStarLength l m k j) := by
  have := R.probability
  have hdep {S : Finset ι} {F : C(R.Field, ℝ)} (hF : WilsonLocalResponse.DependsOn S F) (a : ℝ) :
      WilsonLocalResponse.DependsOn S (a • F) := by
    intro x y hxy
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hF x y hxy]
  have hb {F : C(R.Field, ℝ)} {a : ℝ} (ha : 0 < a) (hF : ∀ x, |F x| ≤ a) :
      ∀ x, |(a⁻¹ • F) x| ≤ 1 := by
    intro x
    simp only [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (hF x) (inv_nonneg.mpr ha.le)).trans_eq (inv_mul_cancel₀ ha.ne')
  have h := R.fourthCumulant_star hR γ hγ hV l m k j
    (A⁻¹ • F) (B⁻¹ • G) (C⁻¹ • H) (D⁻¹ • K) 1 (by norm_num)
    (hdep hFl _) (hdep hGm _) (hdep hHk _) (hdep hKj _)
    (hb hA hF) (hb hB hG) (hb hC hH) (hb hD hK)
  rw [fourthCumulant_smul, abs_mul, abs_of_pos (by positivity : 0 < A⁻¹*B⁻¹*C⁻¹*D⁻¹)] at h
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ A*B*C*D by positivity)
  have he : A*B*C*D*(A⁻¹*B⁻¹*C⁻¹*D⁻¹)=1 := by field_simp
  rw [← mul_assoc, he, one_mul] at hm
  exact hm.trans_eq (by ring)
end Mettapedia.QuantumTheory.YangMills.SU2WilsonSmallField.Spatial.FiniteRangeGibbs

namespace Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
lemma fourthCumulant_sum_right {ι : Type*} (W F G H : C(X, ℝ)) (s : Finset ι) (K : ι → C(X, ℝ)) :
    fourthCumulant μ W F G H (∑ i ∈ s, K i) = ∑ i ∈ s, fourthCumulant μ W F G H (K i) := by
  simp only [fourthCumulant, fourthMoment, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    expectation_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_add]

lemma fourthCumulant_unit_normalizedLaw (W : C(X, ℝ)) (hW : ∀ x, 0 < W x) (F G H K : C(X, ℝ)) :
    fourthCumulant (normalizedLaw μ W) 1 F G H K = fourthCumulant μ W F G H K := by
  simp only [fourthCumulant, fourthMoment, expectation_unit_normalizedLaw μ W hW]

lemma hasDerivAt_interpolated_thirdCumulant (H T F G K : C(X, ℝ)) (t : ℝ) :
    HasDerivAt (fun s => thirdCumulant μ (interpolationWeight H T s) F G K)
      (-fourthCumulant μ (interpolationWeight H T t) F G K T) t := by
  have := nonempty_of_isProbabilityMeasure μ
  have hz : Continuous (fun p : ℝ × X => (0 : C(X, ℝ)) p.2) := continuous_const
  have hw : Continuous (fun p : ℝ × X => interpolationWeight H T p.1 p.2) := by
    simp only [interpolationWeight, ContinuousMap.coe_mk]
    fun_prop
  have hd (s : ℝ) (x : X) : HasDerivAt (fun t => interpolationWeight H T t x)
      (-(1 : ℝ) * (interpolationWeight H T s x * T x)) s := by
    convert (((hasDerivAt_const s (H x)).add ((hasDerivAt_id s).mul_const (T x))).neg.exp) using 1 <;>
      simp [interpolationWeight]
  have h := WilsonBoundaryResponse.hasDerivAt_thirdCumulant μ 1 (interpolationWeight H T)
    (fun _ => T) (fun _ => F) (fun _ => G) (fun _ => K) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    hw (T.continuous.comp continuous_snd) (F.continuous.comp continuous_snd)
    (G.continuous.comp continuous_snd) (K.continuous.comp continuous_snd) hz hz hz hd
    (fun s x => hasDerivAt_const s (F x)) (fun s x => hasDerivAt_const s (G x))
    (fun s x => hasDerivAt_const s (K x)) t (interpolationWeight_pos H T t)
  simpa only [thirdCumulant, thirdMoment, zero_mul, mul_zero, expectation_zero, sub_zero,
    zero_add, add_zero, one_mul, zero_sub, smul_zero] using h
end Mettapedia.QuantumTheory.YangMills.WilsonBlockElimination
