import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy

/-!
# Coupled Haar source flows for generated Wilson densities

A rational homeomorphism of the unit quaternions stretches the source at
identity by 5/4. Its inverse pushforward of Haar measure is dominated by
625/256 times Haar. The proof uses a norm-preserving radial extension and
four-dimensional Hausdorff measure; it does not identify a sharp Haar
Radon--Nikodym derivative.

Source-dependent left translations of every other group variable preserve
conditional product Haar measure. The same distortion constant therefore
holds before the number of variables, lattice volume and history depth.
The Wilson consumer uses the existing complete history cost, including
all field-dependent kernel normalizers and its aligned scalar normalization.
Its unsourced partition is exactly relativeDensity.

The source comparison retains a regular-region defect hypothesis and an
explicit exceptional integral. Neither a completed-reference comparison nor
a nonlinear defect estimate follows from measure transport. At the antipode
the flow is the identity and a positive Wilson source has negative defect;
the exceptional integral cannot be discarded by a global change of variables.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Quaternion Classical
namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceFlow
open SU2WilsonCoordinates SU2WilsonBlockPilot

def denominator (q : ℍ) : ℝ := 41-9*q.re
def mobiusQ (q : ℍ) : ℍ :=
  ⟨(41*q.re-9)/denominator q,40*q.imI/denominator q,
    40*q.imJ/denominator q,40*q.imK/denominator q⟩

lemma denominator_bounds (q : ℍ) (hq : Quaternion.normSq q=1) :
    32≤denominator q ∧ denominator q≤50 := by
  have hh : q.re^2+q.imI^2+q.imJ^2+q.imK^2=1 := by
    simpa [Quaternion.normSq_def',pow_two] using hq
  have hl : -1≤q.re := by nlinarith [sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK,sq_nonneg (q.re+1)]
  have hu : q.re≤1 := by nlinarith [sq_nonneg q.imI,sq_nonneg q.imJ,sq_nonneg q.imK,sq_nonneg (q.re-1)]
  constructor <;> dsimp [denominator] <;> linarith

lemma normSq_mobiusQ (q : ℍ) (hd : denominator q≠0) :
    Quaternion.normSq (mobiusQ q)-1=
      1600*(Quaternion.normSq q-1)/(denominator q)^2 := by
  have he : Quaternion.normSq (mobiusQ q)=
      ((41*q.re-9)^2+(40*q.imI)^2+(40*q.imJ)^2+(40*q.imK)^2)/(denominator q)^2 := by
    rw [Quaternion.normSq_def']
    dsimp [mobiusQ]
    simp only [div_pow]
    ring
  rw [he,div_sub_one (pow_ne_zero 2 hd)]
  congr 1
  rw [Quaternion.normSq_def']
  dsimp [denominator]
  ring

lemma mobiusQ_unit (q : ℍ) (hq : Quaternion.normSq q=1) :
    Quaternion.normSq (mobiusQ q)=1 := by
  have hd : denominator q≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds q hq).1)
  have hh := normSq_mobiusQ q hd
  rw [hq,sub_self,mul_zero,zero_div] at hh
  linarith only [hh]

open Set MeasureTheory
open scoped InnerProductSpace NNReal ENNReal
abbrev Sphere := Metric.sphere (0:ℍ) 1

def direction (q : ℍ) (hq : q≠0) : Sphere :=
  ⟨‖q‖⁻¹ • q,by simp [norm_smul,hq]⟩

lemma reconstruct (q : ℍ) (hq : q≠0) : ‖q‖ • (direction q hq : ℍ)=q := by
  simp [direction,smul_smul,norm_ne_zero_iff.mpr hq]

def radialExtension (f : Sphere→Sphere) (q : ℍ) : ℍ :=
  if hq : q=0 then 0 else ‖q‖ • (f (direction q hq) : ℍ)

lemma norm_radialExtension (f : Sphere→Sphere) (q : ℍ) : ‖radialExtension f q‖=‖q‖ := by
  by_cases hq : q=0
  · subst q;simp [radialExtension]
  · have hf : ‖(f (direction q hq) : ℍ)‖=1 := mem_sphere_zero_iff_norm.mp (f (direction q hq)).property
    simp [radialExtension,hq,norm_smul,hf]

lemma polar_sq (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (a b : ℍ) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    ‖r • a-s • b‖^2=(r-s)^2+r*s*‖a-b‖^2 := by
  simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs,
    real_inner_smul_left,inner_smul_right,ha,hb]
  ring

lemma radialExtension_lipschitz (K : ℝ≥0) (hK : (1:ℝ)≤K)
    (f : Sphere→Sphere) (hf : LipschitzWith K f) : LipschitzWith K (radialExtension f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm]
  by_cases hx : x=0
  · subst x
    have h0 : radialExtension f 0=0 := by simp [radialExtension]
    simpa only [h0,zero_sub,norm_neg,norm_radialExtension,one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg y)
  by_cases hy : y=0
  · subst y
    have h0 : radialExtension f 0=0 := by simp [radialExtension]
    simpa only [h0,sub_zero,norm_radialExtension,one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg x)
  let a:=direction x hx
  let b:=direction y hy
  have ha : ‖(a:ℍ)‖=1 := mem_sphere_zero_iff_norm.mp a.property
  have hb : ‖(b:ℍ)‖=1 := mem_sphere_zero_iff_norm.mp b.property
  have hfa : ‖(f a:ℍ)‖=1 := mem_sphere_zero_iff_norm.mp (f a).property
  have hfb : ‖(f b:ℍ)‖=1 := mem_sphere_zero_iff_norm.mp (f b).property
  have hi := polar_sq ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y) a b ha hb
  rw [reconstruct x hx,reconstruct y hy] at hi
  have ho := polar_sq ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y) (f a) (f b) hfa hfb
  have hh := hf.dist_le_mul a b
  change dist (f a:ℍ) (f b:ℍ)≤(K:ℝ)*dist (a:ℍ) (b:ℍ) at hh
  simp only [dist_eq_norm] at hh
  have hsq := (sq_le_sq₀ (norm_nonneg ((f a:ℍ)-f b)) (by positivity : 0≤(K:ℝ)*‖(a:ℍ)-b‖)).mpr hh
  rw [mul_pow] at hsq
  have hm := mul_le_mul_of_nonneg_left hsq (mul_nonneg (norm_nonneg x) (norm_nonneg y))
  have hk : (1:ℝ)≤(K:ℝ)^2 := by nlinarith only [hK]
  have hk' := mul_le_mul_of_nonneg_right hk (sq_nonneg (‖x‖-‖y‖))
  rw [radialExtension,radialExtension,dite_eq_right hx,dite_eq_right hy]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤(K:ℝ)*‖x-y‖)).mp
  rw [mul_pow]
  change ‖‖x‖ • (f a:ℍ)-‖y‖ • (f b:ℍ)‖^2≤(K:ℝ)^2*‖x-y‖^2
  nlinarith only [hi,ho,hm,hk']

lemma radialExtension_smul (f : Sphere→Sphere) (r : ℝ) (hr : 0<r) (u : Sphere) :
    radialExtension f (r • (u:ℍ))=r • (f u:ℍ) := by
  have hu : ‖(u:ℍ)‖=1 := mem_sphere_zero_iff_norm.mp u.property
  have hu0 : (u:ℍ)≠0 := by intro h;rw [h,norm_zero] at hu;norm_num at hu
  have hx : r • (u:ℍ)≠0 := smul_ne_zero hr.ne' hu0
  have hd : direction (r • (u:ℍ)) hx=u := by
    apply Subtype.ext
    simp [direction,norm_smul,abs_of_pos hr,hu,smul_smul,hr.ne']
  simp [radialExtension,hx,hd,norm_smul,abs_of_pos hr,hu]

end Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceFlow

open scoped InnerProductSpace ENNReal NNReal
open MeasureTheory Set
namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceFlow

lemma normSq_sub_inner (q p : ℍ) :
    Quaternion.normSq (q-p)=Quaternion.normSq q+Quaternion.normSq p-2*⟪q,p⟫_ℝ := by
  simp only [Quaternion.normSq_eq_norm_mul_self]
  nlinarith only [norm_sub_sq_real q p]

lemma inner_mobiusQ (q p : ℍ) (hq : denominator q≠0) (hp : denominator p≠0) :
    ⟪mobiusQ q,mobiusQ p⟫_ℝ-1=
      (1600/(denominator q*denominator p))*(⟪q,p⟫_ℝ-1) := by
  have he : ⟪mobiusQ q,mobiusQ p⟫_ℝ=
      ((41*q.re-9)*(41*p.re-9)+1600*(q.imI*p.imI+q.imJ*p.imJ+q.imK*p.imK))/
        (denominator q*denominator p) := by
    rw [Quaternion.inner_def]
    simp only [Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
    dsimp [mobiusQ]
    field_simp [hq,hp]
    ring
  rw [he,div_sub_one (mul_ne_zero hq hp)]
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul,Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
  dsimp [denominator]
  field_simp [show 41-9*q.re≠0 from hq,show 41-9*p.re≠0 from hp]
  ring

lemma normSq_mobiusQ_sub (q p : ℍ) (hq : Quaternion.normSq q=1) (hp : Quaternion.normSq p=1) :
    Quaternion.normSq (mobiusQ q-mobiusQ p)=
      (1600/(denominator q*denominator p))*Quaternion.normSq (q-p) := by
  have hq0 : denominator q≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds q hq).1)
  have hp0 : denominator p≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds p hp).1)
  have hi := inner_mobiusQ q p hq0 hp0
  rw [normSq_sub_inner,normSq_sub_inner,mobiusQ_unit q hq,mobiusQ_unit p hp,hq,hp]
  nlinarith only [hi]

lemma mobiusQ_lipschitz (q p : ℍ) (hq : Quaternion.normSq q=1) (hp : Quaternion.normSq p=1) :
    ‖mobiusQ q-mobiusQ p‖≤(5/4:ℝ)*‖q-p‖ := by
  have hdq := (denominator_bounds q hq).1
  have hdp := (denominator_bounds p hp).1
  have hprod : (1024:ℝ)≤denominator q*denominator p := by nlinarith only [hdq,hdp]
  have hk : 1600/(denominator q*denominator p)≤(5/4:ℝ)^2 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hprod)).mpr
    nlinarith only [hprod]
  have hsq := normSq_mobiusQ_sub q p hq hp
  rw [Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_eq_norm_mul_self] at hsq
  have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg ‖q-p‖)
  nlinarith only [hsq,hm,norm_nonneg (mobiusQ q-mobiusQ p),norm_nonneg (q-p)]

lemma volume_image_lipschitz (K : ℝ≥0) (f : ℍ→ℍ) (hf : LipschitzWith K f) (s : Set ℍ) :
    volume (f '' s)≤(K:ℝ≥0∞)^4*volume s := by
  let ν : Measure ℍ := MeasureTheory.Measure.hausdorffMeasure (Module.finrank ℝ ℍ)
  let c := Measure.addHaarScalarFactor volume ν
  have he : (volume : Measure ℍ)=c • ν := Measure.isAddLeftInvariant_eq_smul volume ν
  have hh : ν (f '' s)≤(K:ℝ≥0∞)^4*ν s := by
    have h := hf.hausdorffMeasure_image_le (d:=(Module.finrank ℝ ℍ:ℝ)) (by positivity) s
    simpa only [ν,Quaternion.finrank_eq_four,Nat.cast_ofNat,ENNReal.rpow_ofNat] using h
  calc
    _=(c:ℝ≥0∞)*ν (f '' s) := by rw [he];rfl
    _≤(c:ℝ≥0∞)*((K:ℝ≥0∞)^4*ν s) := mul_le_mul_of_nonneg_left hh (by positivity)
    _=(K:ℝ≥0∞)^4*volume s := by
      rw [he]
      simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
      ring

open Set MeasureTheory
open scoped Pointwise ENNReal NNReal

lemma radialExtension_cone (f : Sphere→Sphere) (s : Set Sphere) :
    radialExtension f '' (Ioo (0:ℝ) 1 • (Subtype.val '' s))=
      Ioo (0:ℝ) 1 • (Subtype.val '' (f '' s)) := by
  ext z
  constructor
  · rintro ⟨y,⟨r,hr,y,⟨u,hu,rfl⟩,rfl⟩,rfl⟩
    exact ⟨r,hr,(f u:ℍ),⟨f u,⟨u,hu,rfl⟩,rfl⟩,(radialExtension_smul f r hr.1 u).symm⟩
  · rintro ⟨r,hr,y,⟨v,⟨u,hu,rfl⟩,rfl⟩,rfl⟩
    exact ⟨r • (u:ℍ),⟨r,hr,(u:ℍ),⟨u,hu,rfl⟩,rfl⟩,radialExtension_smul f r hr.1 u⟩

lemma sphere_image_lipschitz (K : ℝ≥0) (hK : (1:ℝ)≤K)
    (f : Sphere≃ₜSphere) (hf : LipschitzWith K f) (s : Set Sphere) (hs : MeasurableSet s) :
    (volume : Measure ℍ).toSphere (f '' s)≤(K:ℝ≥0∞)^4*(volume : Measure ℍ).toSphere s := by
  have hs' : MeasurableSet (f '' s) := f.measurableEmbedding.measurableSet_image.mpr hs
  rw [Measure.toSphere_apply' volume hs',Measure.toSphere_apply' volume hs,
    Quaternion.finrank_eq_four]
  have h := volume_image_lipschitz K (radialExtension f) (radialExtension_lipschitz K hK f hf)
    (Ioo (0:ℝ) 1 • (Subtype.val '' s))
  rw [radialExtension_cone] at h
  calc
    _≤4*((K:ℝ≥0∞)^4*volume (Ioo (0:ℝ) 1 • (Subtype.val '' s))) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _=_ := by ring

lemma denominator_neg_mobiusQ (q : ℍ) (hq : denominator q≠0) :
    denominator (-mobiusQ q)=1600/denominator q := by
  change 41-9*(-((41*q.re-9)/denominator q))=1600/denominator q
  field_simp
  dsimp [denominator]
  ring

lemma inverse_mobiusQ (q : ℍ) (hq : denominator q≠0) :
    -mobiusQ (-mobiusQ q)=q := by
  have hd := denominator_neg_mobiusQ q hq
  apply Quaternion.ext
  · change -((41*(-(mobiusQ q).re)-9)/denominator (-mobiusQ q))=q.re
    rw [hd]
    change -((41*(-((41*q.re-9)/denominator q))-9)/(1600/denominator q))=q.re
    field_simp
    dsimp [denominator]
    ring
  · change -(40*(-(mobiusQ q).imI)/denominator (-mobiusQ q))=q.imI
    rw [hd]
    change -(40*(-(40*q.imI/denominator q))/(1600/denominator q))=q.imI
    field_simp
    ring
  · change -(40*(-(mobiusQ q).imJ)/denominator (-mobiusQ q))=q.imJ
    rw [hd]
    change -(40*(-(40*q.imJ/denominator q))/(1600/denominator q))=q.imJ
    field_simp
    ring
  · change -(40*(-(mobiusQ q).imK)/denominator (-mobiusQ q))=q.imK
    rw [hd]
    change -(40*(-(40*q.imK/denominator q))/(1600/denominator q))=q.imK
    field_simp
    ring

lemma sphere_normSq (q : Sphere) : Quaternion.normSq (q:ℍ)=1 := by
  have h : ‖(q:ℍ)‖=1 := mem_sphere_zero_iff_norm.mp q.property
  simp [Quaternion.normSq_eq_norm_mul_self,h]

def sphereMobius (q : Sphere) : Sphere := ⟨mobiusQ q,by
  rw [mem_sphere_zero_iff_norm]
  have h := mobiusQ_unit q (sphere_normSq q)
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith only [h,norm_nonneg (mobiusQ q)]⟩

def sphereNeg (q : Sphere) : Sphere := ⟨-(q:ℍ),by
  simpa only [mem_sphere_zero_iff_norm,norm_neg] using mem_sphere_zero_iff_norm.mp q.property⟩

lemma sphereMobius_lipschitz : LipschitzWith (5/4:ℝ≥0) sphereMobius := by
  apply LipschitzWith.of_dist_le_mul
  intro q p
  change dist (mobiusQ q) (mobiusQ p)≤(5/4:ℝ≥0)*dist (q:ℍ) (p:ℍ)
  simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_ofNat] using
    mobiusQ_lipschitz q p (sphere_normSq q) (sphere_normSq p)

lemma continuous_sphereNeg : Continuous sphereNeg := by
  exact continuous_subtype_val.neg.subtype_mk _

def sphereMobiusHomeomorph : Sphere≃ₜSphere where
  toFun := sphereMobius
  invFun := fun q=>sphereNeg (sphereMobius (sphereNeg q))
  left_inv q := by
    apply Subtype.ext
    exact inverse_mobiusQ q (ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds q (sphere_normSq q)).1))
  right_inv q := by
    apply Subtype.ext
    change mobiusQ (-mobiusQ (-(q:ℍ)))=(q:ℍ)
    have h := inverse_mobiusQ (-q:ℍ)
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (denominator_bounds (-q:ℍ) (by simpa using sphere_normSq q)).1))
    simpa only [neg_neg] using congrArg Neg.neg h
  continuous_toFun := sphereMobius_lipschitz.continuous
  continuous_invFun := continuous_sphereNeg.comp (sphereMobius_lipschitz.continuous.comp continuous_sphereNeg)

open SU2WilsonCoordinates SU2WilsonBlockPilot Set MeasureTheory
open scoped ENNReal NNReal

def sourceHomeomorph : SU2≃ₜSU2 :=
  sphereHomeomorph.trans (sphereMobiusHomeomorph.trans sphereHomeomorph.symm)

lemma sourceHomeomorph_sphere (u : SU2) :
    sphereHomeomorph (sourceHomeomorph u)=sphereMobiusHomeomorph (sphereHomeomorph u) := by
  simp [sourceHomeomorph]

lemma surface_image_haar (s : Set SU2) (hs : MeasurableSet s) :
    (volume : Measure ℍ).toSphere (sphereHomeomorph '' s)=
      ENNReal.ofReal (2*Real.pi^2)*su2Haar s := by
  have h := congrArg (fun μ : Measure SU2=>μ s) spherePush_eq_haar
  rw [spherePush,Measure.map_apply sphereHomeomorph.symm.measurable hs,
    Measure.smul_apply,smul_eq_mul] at h
  simpa only [sphereHomeomorph.image_eq_preimage_symm] using h

lemma sourceHomeomorph_haar_image (s : Set SU2) (hs : MeasurableSet s) :
    su2Haar (sourceHomeomorph '' s)≤(625/256:ℝ≥0∞)*su2Haar s := by
  have hs' := sphereHomeomorph.measurableEmbedding.measurableSet_image.mpr hs
  have hm := sourceHomeomorph.measurableEmbedding.measurableSet_image.mpr hs
  have he : sphereHomeomorph '' (sourceHomeomorph '' s)=
      sphereMobiusHomeomorph '' (sphereHomeomorph '' s) := by
    rw [Set.image_image,Set.image_image]
    congr 1
    funext u
    exact sourceHomeomorph_sphere u
  have h := sphere_image_lipschitz (5/4:ℝ≥0) (by norm_num) sphereMobiusHomeomorph
    sphereMobius_lipschitz (sphereHomeomorph '' s) hs'
  rw [←he,surface_image_haar _ hm,surface_image_haar _ hs] at h
  have h0 : ENNReal.ofReal (2*Real.pi^2)≠0 := by positivity
  have hc : ((5/4:ℝ≥0):ℝ≥0∞)^4=(625/256:ℝ≥0∞) := by
    calc
      _=(((5/4:ℝ≥0)^4:ℝ≥0):ℝ≥0∞) := rfl
      _=((625/256:ℝ≥0):ℝ≥0∞) := by congr 1;norm_num
      _=_ := by rw [ENNReal.coe_div (by norm_num)];rfl
  rw [hc] at h
  have h' : su2Haar (sourceHomeomorph '' s)*ENNReal.ofReal (2*Real.pi^2)≤
      ((625/256:ℝ≥0∞)*su2Haar s)*ENNReal.ofReal (2*Real.pi^2) := by
    convert h using 1 <;> ring
  exact (ENNReal.mul_le_mul_iff_left h0 ENNReal.ofReal_ne_top).mp h'

lemma sourceHomeomorph_inverse_map_le : su2Haar.map sourceHomeomorph.symm≤(625/256:ℝ≥0∞) • su2Haar := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply sourceHomeomorph.symm.measurable hs,Measure.smul_apply,smul_eq_mul,
    ←sourceHomeomorph.image_eq_preimage_symm]
  exact sourceHomeomorph_haar_image s hs

lemma sourceHomeomorph_lintegral (f : SU2→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻u,f u ∂su2Haar)≤(625/256:ℝ≥0∞)*(∫⁻u,f (sourceHomeomorph u) ∂su2Haar) := by
  let g := fun u=>f (sourceHomeomorph u)
  have hg : Measurable g := hf.comp sourceHomeomorph.measurable
  have h := lintegral_mono' sourceHomeomorph_inverse_map_le (le_refl g)
  rw [lintegral_map hg sourceHomeomorph.symm.measurable,lintegral_smul_measure] at h
  simpa only [g,sourceHomeomorph.apply_symm_apply,smul_eq_mul] using h

open SU2WilsonBlockPilot MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

def jointHaar : Measure (SU2×(ι→SU2)) := su2Haar.prod (Measure.pi (fun _ : ι=>su2Haar))

def sourceFlow (a : SU2→ι→SU2) (z : SU2×(ι→SU2)) : SU2×(ι→SU2) :=
  (sourceHomeomorph z.1,fun i=>a z.1 i*z.2 i)

omit [Fintype ι] in
lemma measurable_sourceFlow (a : SU2→ι→SU2) (ha : Measurable a) : Measurable (sourceFlow a) := by
  apply Measurable.prodMk
  · exact sourceHomeomorph.measurable.comp measurable_fst
  · apply measurable_pi_lambda
    intro i
    exact ((measurable_pi_apply i).comp (ha.comp measurable_fst)).mul
      ((measurable_pi_apply i).comp measurable_snd)

lemma sourceFlow_lintegral (a : SU2→ι→SU2) (ha : Measurable a)
    (f : SU2×(ι→SU2)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻z,f z ∂jointHaar)≤(625/256:ℝ≥0∞)*(∫⁻z,f (sourceFlow a z) ∂jointHaar) := by
  have hi (u : SU2) :
      (∫⁻v,f (sourceHomeomorph u,fun i=>a u i*v i) ∂Measure.pi (fun _ : ι=>su2Haar))=
      ∫⁻v,f (sourceHomeomorph u,v) ∂Measure.pi (fun _ : ι=>su2Haar) := by
    have hm := measurePreserving_pi (fun _ : ι=>su2Haar) (fun _=>su2Haar)
      (fun i=>measurePreserving_mul_left su2Haar (a u i))
    exact hm.lintegral_comp (hf.comp (measurable_const.prodMk measurable_id))
  have h := sourceHomeomorph_lintegral
    (fun u=>∫⁻v,f (u,v) ∂Measure.pi (fun _ : ι=>su2Haar)) hf.lintegral_prod_right'
  rw [jointHaar,lintegral_prod f hf.aemeasurable,
    lintegral_prod (fun z=>f (sourceFlow a z)) (hf.comp (measurable_sourceFlow a ha)).aemeasurable]
  simpa only [sourceFlow,hi] using h

open SU2WilsonBlockPilot MeasureTheory
open scoped ENNReal
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def splitSource (e : κ) : (κ→SU2)≃ᵐ(SU2×({i : κ // i≠e}→SU2)) := by
  letI : Unique {i : κ // i=e} := ⟨⟨e,rfl⟩,fun i=>Subtype.ext i.property⟩
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ=>SU2) (fun i=>i=e)).trans
    ((MeasurableEquiv.piUnique (fun _ : {i : κ // i=e}=>SU2)).prodCongr (MeasurableEquiv.refl _))

lemma measurePreserving_splitSource (e : κ) :
    MeasurePreserving (splitSource e) (Measure.pi (fun _ : κ=>su2Haar)) jointHaar := by
  letI : Unique {i : κ // i=e} := ⟨⟨e,rfl⟩,fun i=>Subtype.ext i.property⟩
  have hm : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ=>SU2) (fun i=>i=e))
      (Measure.pi (fun _ : κ=>su2Haar))
      ((Measure.pi (fun _ : {i : κ // i=e}=>su2Haar)).prod
        (Measure.pi (fun _ : {i : κ // i≠e}=>su2Haar))) := by
    have h := measurePreserving_piEquivPiSubtypeProd (fun _ : κ=>su2Haar) (fun i=>i=e)
    rw [Subsingleton.elim (Subtype.fintype (fun i => i=e))
      (inferInstance : Fintype {i : κ // i=e})] at h
    exact h
  exact ((measurePreserving_piUnique (fun _ : {i : κ // i=e}=>su2Haar)).prod
    (MeasurePreserving.id (Measure.pi (fun _ : {i : κ // i≠e}=>su2Haar)))).comp hm

def indexedSourceFlow (e : κ) (a : SU2→{i : κ // i≠e}→SU2) : (κ→SU2)→(κ→SU2) :=
  fun u=>(splitSource e).symm (sourceFlow a (splitSource e u))

lemma indexedSourceFlow_lintegral (e : κ) (a : SU2→{i : κ // i≠e}→SU2) (ha : Measurable a)
    (f : (κ→SU2)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻u,f u ∂Measure.pi (fun _ : κ=>su2Haar))≤
      (625/256:ℝ≥0∞)*(∫⁻u,f (indexedSourceFlow e a u) ∂Measure.pi (fun _ : κ=>su2Haar)) := by
  have h := sourceFlow_lintegral a ha (fun z=>f ((splitSource e).symm z))
    (hf.comp (splitSource e).symm.measurable)
  have h0 := MeasurePreserving.symm (splitSource e) (measurePreserving_splitSource e)
  rw [h0.lintegral_comp (hf)] at h
  have h1 := (measurePreserving_splitSource e).lintegral_comp
    ((hf.comp (splitSource e).symm.measurable).comp (measurable_sourceFlow a ha))
  simpa only [indexedSourceFlow,Function.comp_def] using h.trans_eq (congrArg (fun x=>(625/256:ℝ≥0∞)*x) h1.symm)

open SU2WilsonBlockPilot MeasureTheory Set
open scoped ENNReal
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The exceptional integral is evaluated after the full source flow. -/
def sourceBadIntegrand (e : κ) (a : SU2→{i : κ // i≠e}→SU2)
    (H J : (κ→SU2)→ℝ) (G : Set (κ→SU2)) : (κ→SU2)→ℝ≥0∞ :=
  Gᶜ.indicator (fun u=>ENNReal.ofReal (Real.exp (-H (indexedSourceFlow e a u)+J (indexedSourceFlow e a u))))

lemma sourceFlow_partition_bound (e : κ) (a : SU2→{i : κ // i≠e}→SU2) (ha : Measurable a)
    (H J : (κ→SU2)→ℝ) (hH : Measurable H) (hJ : Measurable J)
    (G : Set (κ→SU2)) (δ : ℝ)
    (hgood : ∀u∈G,-δ≤H (indexedSourceFlow e a u)-H u-J (indexedSourceFlow e a u)) :
    (∫⁻u,ENNReal.ofReal (Real.exp (-H u+J u)) ∂Measure.pi (fun _ : κ=>su2Haar))≤
      (625/256:ℝ≥0∞)*(ENNReal.ofReal (Real.exp δ)*
        (∫⁻u,ENNReal.ofReal (Real.exp (-H u)) ∂Measure.pi (fun _ : κ=>su2Haar))+
        ∫⁻u,sourceBadIntegrand e a H J G u ∂Measure.pi (fun _ : κ=>su2Haar)) := by
  have hbase : Measurable (fun u=>ENNReal.ofReal (Real.exp (-H u))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hH.neg)
  have ht : Measurable (fun u=>ENNReal.ofReal (Real.exp (-H u+J u))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hH.neg.add hJ))
  have hp (u : κ→SU2) :
      ENNReal.ofReal (Real.exp (-H (indexedSourceFlow e a u)+J (indexedSourceFlow e a u)))≤
      ENNReal.ofReal (Real.exp δ)*ENNReal.ofReal (Real.exp (-H u))+sourceBadIntegrand e a H J G u := by
    by_cases hu : u∈G
    · have hb := hgood u hu
      rw [sourceBadIntegrand,indicator_of_notMem (show u∉Gᶜ from fun h=>h hu),add_zero,
        ←ENNReal.ofReal_mul (Real.exp_nonneg δ),←Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [hb]))
    · rw [sourceBadIntegrand,indicator_of_mem (show u∈Gᶜ from hu)]
      exact le_add_self
  calc
    _≤(625/256:ℝ≥0∞)*(∫⁻u,ENNReal.ofReal (Real.exp (-H (indexedSourceFlow e a u)+J (indexedSourceFlow e a u)))
        ∂Measure.pi (fun _ : κ=>su2Haar)) := indexedSourceFlow_lintegral e a ha _ ht
    _≤(625/256:ℝ≥0∞)*(∫⁻u,ENNReal.ofReal (Real.exp δ)*ENNReal.ofReal (Real.exp (-H u))+
        sourceBadIntegrand e a H J G u ∂Measure.pi (fun _ : κ=>su2Haar)) := by
      exact mul_le_mul_of_nonneg_left (lintegral_mono hp) (by positivity)
    _=_ := by rw [lintegral_add_left (hbase.const_mul _) _,lintegral_const_mul _ hbase]

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedRooted SU2WilsonAveragedHaarFrames
open SU2WilsonAveragedRelativeEntropy WilsonDyadicGeometry SU2WilsonAveragedBlock MeasureTheory
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedClassical SU2WilsonAveragedLaplace SU2WilsonAveragedCartanJets
open scoped ENNReal

def historyGroupCost (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k)) : C(NoiseConfig n j,ℝ) :=
  (historyCost n j β α).comp ⟨fun u=>(V,freeHistory n B j u),
    continuous_const.prodMk (continuous_freeHistory n B j)⟩

lemma historyGroupCost_partition (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k) :
    (∫⁻u,ENNReal.ofReal (Real.exp (-historyGroupCost n j β α V B u))
      ∂Measure.pi (fun _ : NoiseIndex n j=>su2Haar))=ENNReal.ofReal (relativeDensity n j β α V) := by
  have hc : Continuous (fun u : NoiseConfig n j=>Real.exp (-historyGroupCost n j β α V B u)) :=
    Real.continuous_exp.comp (historyGroupCost n j β α V B).continuous.neg
  have hi := CompactTransferGap.IntegralKernel.integrable_continuous_fun
    (Measure.pi (fun _ : NoiseIndex n j=>su2Haar)) hc
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun u=>(Real.exp_pos _).le))]
  congr 1
  exact (relativeDensity_eq_freeReferenceIntegral n j B hflat hblock β α V).symm

/-- All previous fields are moved and integrated. The exceptional integral and
actual generated normalizer are retained; neither is identified with a
completed reference partition. The local defect bound remains a hypothesis. -/
theorem actual_source_bound (n j : ℕ) (β α : ℝ) (V : Field n)
    (B : ∀k,Field (scaleIndex n k))
    (hflat : ∀k,SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n k) (B k)=0)
    (hblock : ∀k,blockField (B (k+1))=B k)
    (e : NoiseIndex n j) (a : SU2→{i : NoiseIndex n j // i≠e}→SU2) (ha : Measurable a)
    (J : C(NoiseConfig n j,ℝ)) (G : Set (NoiseConfig n j)) (δ : ℝ)
    (hgood : ∀u∈G,-δ≤historyGroupCost n j β α V B (indexedSourceFlow e a u)-
      historyGroupCost n j β α V B u-J (indexedSourceFlow e a u)) :
    (∫⁻u,ENNReal.ofReal (Real.exp (-historyGroupCost n j β α V B u+J u))
      ∂Measure.pi (fun _ : NoiseIndex n j=>su2Haar))≤
      (625/256:ℝ≥0∞)*(ENNReal.ofReal (Real.exp δ)*ENNReal.ofReal (relativeDensity n j β α V)+
        ∫⁻u,sourceBadIntegrand e a (historyGroupCost n j β α V B) J G u
          ∂Measure.pi (fun _ : NoiseIndex n j=>su2Haar)) := by
  have h := sourceFlow_partition_bound e a ha (historyGroupCost n j β α V B) J
    (historyGroupCost n j β α V B).continuous.measurable J.continuous.measurable G δ hgood
  rw [historyGroupCost_partition n j β α V B hflat hblock] at h
  exact h

/-- Scalar or colour-mixing reference response coefficients give actual
source-dependent Haar translations on every other free group. -/
def responseTranslations {ι : Type*} (C : ι→Vector→L[ℝ]Vector) : SU2→ι→SU2 :=
  fun u i=>expChart (C i (vector u))

lemma continuous_responseTranslations {ι : Type*} (C : ι→Vector→L[ℝ]Vector) :
    Continuous (responseTranslations C) := by
  apply continuous_pi
  intro i
  exact continuous_expChart.comp ((C i).continuous.comp continuous_vector)

open SU2WilsonCoordinates SU2WilsonBlockPilot MeasureTheory Set
open scoped InnerProductSpace

def southSphere : Sphere := ⟨(-1:ℍ),by simp⟩
def southPole : SU2 := sphereHomeomorph.symm southSphere

lemma quaternion_southPole : quaternion southPole=(-1:ℍ) :=
  congrArg Subtype.val (sphereHomeomorph.apply_symm_apply southSphere)

lemma sourceHomeomorph_southPole : sourceHomeomorph southPole=southPole := by
  apply sphereHomeomorph.injective
  rw [sourceHomeomorph_sphere]
  change sphereMobiusHomeomorph (sphereHomeomorph (sphereHomeomorph.symm southSphere))=
    sphereHomeomorph (sphereHomeomorph.symm southSphere)
  rw [sphereHomeomorph.apply_symm_apply]
  apply Subtype.ext
  change mobiusQ (-1)=(-1:ℍ)
  apply Quaternion.ext <;> norm_num [mobiusQ,denominator]

lemma vector_southPole : vector southPole=0 := by
  rw [vector,quaternion_southPole]
  ext i
  fin_cases i <;> simp [vectorL]

lemma sourceFlow_southPole {ι : Type*} (C : ι→Vector→L[ℝ]Vector) (v : ι→SU2) :
    sourceFlow (responseTranslations C) (southPole,v)=(southPole,v) := by
  rw [sourceFlow,sourceHomeomorph_southPole]
  congr 1
  funext i
  simp [responseTranslations,vector_southPole]

lemma southPole_potential : SU2WilsonBlockIntegration.potential southPole=2 := by
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re,quaternion_southPole]
  norm_num

/-- The nonlinear source defect is genuinely negative at the antipode,
independently of the underlying cost. A global regular-region argument
cannot discard the exceptional integral. -/
theorem source_defect_southPole {ι : Type*} (C : ι→Vector→L[ℝ]Vector)
    (H : SU2×(ι→SU2)→ℝ) (v : ι→SU2) (t β : ℝ) :
    H (sourceFlow (responseTranslations C) (southPole,v))-H (southPole,v)-
      t*β*SU2WilsonBlockIntegration.potential (sourceFlow (responseTranslations C) (southPole,v)).1=
      -2*t*β := by
  rw [sourceFlow_southPole]
  simp only [sub_self,southPole_potential]
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonHaarSourceFlow
