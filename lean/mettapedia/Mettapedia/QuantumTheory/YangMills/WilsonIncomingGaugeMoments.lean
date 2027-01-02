/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonIncomingRelativeScore

/-!
# Incoming angular moments under fixed retention

The older site gauges are Haar symmetries of the prior. At fixed current
field, the incoming kernel tilts a gauge by the sum of the eight incident
oriented means. Disjoint stars allow the angular excesses to be integrated
with their own exact Haar normalizers. A comparison of the link rows with
the neighbor centers separates this integration from the remaining
alignment of the older gauge data.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical Quaternion Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonIncomingGaugeMoments

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedBlock SU2WilsonAveragedKernel SU2WilsonAveragedPaths
open SU2WilsonAveragedLinearization (quaternion_inv_star)
open WilsonIncomingGaugeResponse
open WilsonKernelGaugeOrbit (regionGauge liftedRegion boundaryCenterRow
  noBoth_singleton cutLinks mem_cutLinks crosses)
open WilsonMaxwellBlock (lowerSite_doubleSite)
open WilsonBlockElimination

variable {n : ℕ}

private lemma mean_rotateOld (x : Site 4 n) (g : SU2)
    (X : Field (doubleIndex n)) (l : Link 4 n) :
    mean (rotateOld x g X) l =
      quaternion (regionGauge {x} g⁻¹ l.1)*mean X l*
        quaternion (regionGauge {x} g⁻¹ (l.1+step l.2))⁻¹ := by
  rw [rotateOld,mean_gauge]
  simp only [regionGauge,liftedRegion,Set.mem_preimage,lowerSite_doubleSite]
  split_ifs <;> rfl

private lemma center_rotateOld (x : Site 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (g : SU2) :
    center x U (rotateOld x g X)=quaternion g⁻¹*center x U X := by
  simp only [center,mul_sum]
  apply sum_congr rfl
  intro l _
  by_cases ht : l.1∈({x}:Set (Site 4 n))
  · have hh := noBoth_singleton x l ht
    simp only [boundaryCenterRow,ht,hh,ite_true,ite_false,mean_rotateOld,regionGauge,
      inv_one,quaternion_one,mul_one,mul_assoc]
  · by_cases hh : l.1+step l.2∈({x}:Set (Site 4 n))
    · simp only [boundaryCenterRow,ht,hh,ite_true,ite_false,mean_rotateOld,regionGauge,
        quaternion_one,one_mul,inv_inv,star_mul,←quaternion_inv_star,mul_assoc]
    · simp [boundaryCenterRow,ht,hh]

private lemma endpoints_away_of_disjoint {x y : Site 4 n}
    (h : Disjoint (cutLinks {x}) (cutLinks {y})) {l : Link 4 n}
    (hl : l∈cutLinks {y}) : l.1≠x ∧ l.1+step l.2≠x := by
  have hn : l∉cutLinks ({x}:Set (Site 4 n)) := fun hx =>
    disjoint_left.mp h hx hl
  rw [mem_cutLinks] at hn
  constructor
  · intro hx
    have ht : l.1∈({x}:Set (Site 4 n)) := by simp [hx]
    exact hn (fun hh=>noBoth_singleton x l ht (hh.mp ht))
  · intro hx
    have hh : l.1+step l.2∈({x}:Set (Site 4 n)) := by simp [hx]
    exact hn (fun hth=>noBoth_singleton x l (hth.mpr hh) hh)

private lemma center_rotateOld_of_disjoint {x y : Site 4 n}
    (h : Disjoint (cutLinks {x}) (cutLinks {y}))
    (U : Field n) (X : Field (doubleIndex n)) (g : SU2) :
    center y U (rotateOld x g X)=center y U X := by
  rw [center_eq_sum_rows,center_eq_sum_rows]
  apply sum_congr rfl
  intro l hl
  obtain ⟨ht,hh⟩ := endpoints_away_of_disjoint h hl
  have he : mean (rotateOld x g X) l=mean X l := by
    simp [mean_rotateOld,regionGauge,ht,hh,quaternion_one]
  simp [boundaryCenterRow,he]

/-- The loss relative to the best common incoming rotation at a vertex. -/
def gaugeExcess (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) : ℝ :=
  ‖center x U X‖-pairing 1 (center x U X)

@[fun_prop] lemma continuous_gaugeExcess (x : Site 4 n) :
    Continuous (fun p : Field n × Field (doubleIndex n)=>gaugeExcess x p.1 p.2) := by
  unfold gaugeExcess
  fun_prop

private lemma gaugeExcess_rotateOld (x : Site 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (g : SU2) :
    gaugeExcess x U (rotateOld x g X)=‖center x U X‖-pairing g (center x U X) := by
  rw [gaugeExcess,center_rotateOld,norm_mul,norm_quaternion,one_mul]
  have h := pairing_frame g⁻¹ (1:SU2) g (center x U X)
  simpa only [frame_apply,inv_one,quaternion_one,mul_one,inv_mul_cancel] using
    congrArg (‖center x U X‖-·) h

/-- Fixed current field, with any nonnegative mark invariant under the
integrated older gauge. Both integrals retain the incoming kernel. -/
theorem integral_gaugeExcess_le (x : Site 4 n) {s t : ℝ} (hs : 0≤s)
    (ht : 0≤t) (ht' : t≤1/2) (U : Field n)
    (W F : C(Field (doubleIndex n),ℝ))
    (hW : ∀g X, W (gaugeAct g X)=W X) (hW₀ : ∀X,0≤W X)
    (hF : ∀g X, F (rotateOld x g X)=F X) (hF₀ : ∀X,0≤F X) :
    (∫X, W X*density n s (U,X)*(Real.exp (t*s*gaugeExcess x U X)*F X)) ≤
      Real.exp (16*t)*(∫X, W X*density n s (U,X)*F X) := by
  let E : C(Field (doubleIndex n),ℝ) := ⟨fun X=>Real.exp (t*s*gaugeExcess x U X),by fun_prop⟩
  change (∫X,W X*density n s (U,X)*(E*F) X)≤_
  rw [integral_olderGauge x s W hW U (E*F),integral_olderGauge x s W hW U F,
    ←integral_const_mul]
  have hi {f : Field (doubleIndex n)→ℝ} (hf : Continuous f) : Integrable f :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf
  have hg {H : C(Field (doubleIndex n),ℝ)} :
      Continuous (fun X : Field (doubleIndex n)=>
        ∫g : SU2, weight s (center x U X) g*H (rotateOld x g X)) := by
    have hh : Continuous (fun p : Field (doubleIndex n)×SU2=>
        Real.exp (s*pairing p.2 (center x U p.1))*H (rotateOld x p.2 p.1)) := by
      fun_prop
    simpa only [weight,ContinuousMap.coe_mk,Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=(volume : Measure SU2))
        hh (s:=Set.univ) isCompact_univ)
  have hExterior : Continuous (fun X=>W X*exteriorWeight x s U X) := by fun_prop
  apply integral_mono (hi (hExterior.mul (hg (H:=E*F))))
    (hi (continuous_const.mul (hExterior.mul (hg (H:=F)))))
  intro X
  let q := center x U X
  have hpos : 0≤W X*exteriorWeight x s U X :=
    mul_nonneg (hW₀ X) (div_nonneg (density_pos _ _ _).le (weight_pos _ _ _).le)
  simp only [ContinuousMap.mul_apply,E,ContinuousMap.coe_mk,hF,gaugeExcess_rotateOld]
  change W X*exteriorWeight x s U X*
      (∫g : SU2, weight s q g*(Real.exp (t*s*(‖q‖-pairing g q))*F X)) ≤
      Real.exp (16*t)*(W X*exteriorWeight x s U X*
        (∫g : SU2, weight s q g*F X))
  have hh := SU2WilsonAveragedFiniteEnergy.kernel_mismatch_exp_moment_le hs ht ht' q
  simp only [rho,←mul_div_assoc,integral_div] at hh
  have he :
      (∫g : SU2, weight s q g*(Real.exp (t*s*(‖q‖-pairing g q))*F X)) =
        (∫g : SU2, Real.exp (t*s*(‖q‖-pairing g q))*weight s q g)*F X := by
    rw [←integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with g
    ring
  rw [he,integral_mul_const,←Z]
  have hm := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (Z_pos s q)).mp hh) (hF₀ X)
  exact (mul_le_mul_of_nonneg_left hm hpos).trans_eq (by ring)


/-- The exact Haar estimates multiply over edge-disjoint stars. The mark
may depend on the entire older field, with invariance under these gauges. -/
theorem integral_gaugeExcess_sum_le (D : Finset (Site 4 n)) {s t : ℝ} (hs : 0≤s)
    (ht : 0≤t) (ht' : t≤1/2) (U : Field n)
    (W F : C(Field (doubleIndex n),ℝ))
    (hW : ∀g X, W (gaugeAct g X)=W X) (hW₀ : ∀X,0≤W X)
    (hD : ∀ x∈D, ∀ y∈D, x≠y → Disjoint (cutLinks {x}) (cutLinks {y}))
    (hF : ∀x∈D, ∀g X, F (rotateOld x g X)=F X) (hF₀ : ∀X,0≤F X) :
    (∫X, W X*density n s (U,X)*
      (Real.exp (t*s*∑y∈D,gaugeExcess y U X)*F X)) ≤
      Real.exp (16*t*D.card)*(∫X, W X*density n s (U,X)*F X) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    have hsub : D⊆insert x D := subset_insert _ _
    let G : C(Field (doubleIndex n),ℝ) :=
      ⟨fun X=>Real.exp (t*s*∑y∈D,gaugeExcess y U X)*F X, by
        have hsum : Continuous (fun X=>∑y∈D,gaugeExcess y U X) := by
          apply continuous_finsetSum
          intro y _
          fun_prop
        exact (Real.continuous_exp.comp (continuous_const.mul hsum)).mul F.continuous⟩
    have hG (g : SU2) (X : Field (doubleIndex n)) : G (rotateOld x g X)=G X := by
      have he (y : Site 4 n) (hy : y∈D) :
          gaugeExcess y U (rotateOld x g X)=gaugeExcess y U X := by
        have hxy : x≠y := by
          intro he
          exact hx (he.symm ▸ hy)
        rw [gaugeExcess,gaugeExcess,center_rotateOld_of_disjoint
          (hD x (mem_insert_self _ _) y (hsub hy) hxy)]
      simp only [G,ContinuousMap.coe_mk,hF x (mem_insert_self _ _)]
      rw [sum_congr rfl he]
    have hG₀ (X : Field (doubleIndex n)) : 0≤G X :=
      mul_nonneg (Real.exp_pos _).le (hF₀ X)
    have hI := ih (fun y hy z hz hyz=>hD y (hsub hy) z (hsub hz) hyz)
      (fun y hy=>hF y (hsub hy))
    calc
      _ = ∫X, W X*density n s (U,X)*(Real.exp (t*s*gaugeExcess x U X)*G X) := by
        apply integral_congr_ae
        filter_upwards [] with X
        simp only [sum_insert hx,mul_add,Real.exp_add,G,ContinuousMap.coe_mk,mul_assoc]
      _ ≤ Real.exp (16*t)*(∫X, W X*density n s (U,X)*G X) :=
        integral_gaugeExcess_le x hs ht ht' U W G hW hW₀ hG hG₀
      _ ≤ Real.exp (16*t)*(Real.exp (16*t*D.card)*
          (∫X, W X*density n s (U,X)*F X)) :=
        mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
      _ = _ := by
        rw [←mul_assoc,←Real.exp_add,card_insert_of_notMem hx,Nat.cast_succ]
        congr 2
        ring


/-- For an incident link, the endpoint other than the given vertex. -/
def oppositeEndpoint (x : Site 4 n) (l : Link 4 n) : Site 4 n :=
  if l.1=x then l.1+step l.2 else l.1

def neighborSites (x : Site 4 n) : Finset (Site 4 n) :=
  (cutLinks {x}).image (oppositeEndpoint x)

private lemma head_eq_of_mem_star {x : Site 4 n} {l : Link 4 n}
    (hl : l∈cutLinks {x}) (ht : l.1≠x) : l.1+step l.2=x := by
  by_contra hh
  exact (mem_cutLinks {x} l).mp hl (by simp [ht,hh])

private lemma step_injective : Function.Injective (step (d:=4) (n:=n)) := by
  intro μ ν h
  by_contra hne
  have hh := congrFun h μ
  have : Fact (1<n+3) := ⟨by omega⟩
  exact one_ne_zero (by simpa only [step,ite_true,ite_eq_right hne] using hh)

private lemma add_steps_ne_zero (μ ν : Fin 4) : step (n:=n) μ+step ν≠0 := by
  intro h
  have hμ := congrFun h μ
  have : Fact (1<n+3) := ⟨by omega⟩
  by_cases hne : μ=ν
  · have h2 : (2:ZMod (n+3))=0 := by
      simpa only [hne,Pi.add_apply,Pi.zero_apply,step,ite_true,one_add_one_eq_two] using hμ
    have hv := congrArg ZMod.val h2
    rw [show (2:ZMod (n+3))=((2:ℕ):ZMod (n+3)) from rfl,
      ZMod.val_natCast_of_lt (by omega : 2<n+3),ZMod.val_zero] at hv
    omega
  · exact one_ne_zero (by
      simpa only [Pi.add_apply,Pi.zero_apply,step,ite_true,ite_eq_right hne,add_zero] using hμ)

private lemma oppositeEndpoint_injOn (x : Site 4 n) :
    Set.InjOn (oppositeEndpoint x) (↑(cutLinks {x}) : Set (Link 4 n)) := by
  intro l hl k hk h
  change l∈cutLinks {x} at hl
  change k∈cutLinks {x} at hk
  by_cases hlt : l.1=x <;> by_cases hkt : k.1=x
  · have hs : step (n:=n) l.2=step k.2 := add_left_cancel
      (by simpa only [oppositeEndpoint,hlt,hkt,ite_true] using h)
    exact Prod.ext (hlt.trans hkt.symm) (step_injective hs)
  · have hh := head_eq_of_mem_star hk hkt
    have he : x+step l.2=k.1 := by
      simpa only [oppositeEndpoint,hlt,hkt,ite_true,ite_false] using h
    exact False.elim (add_steps_ne_zero l.2 k.2 (add_left_cancel (by
      rw [←add_assoc,he,hh,add_zero])))
  · have hh := head_eq_of_mem_star hl hlt
    have he : x+step k.2=l.1 := by
      simpa only [oppositeEndpoint,hlt,hkt,ite_true,ite_false] using h.symm
    exact False.elim (add_steps_ne_zero k.2 l.2 (add_left_cancel (by
      rw [←add_assoc,he,hh,add_zero])))
  · have he : l.1=k.1 := by simpa only [oppositeEndpoint,hlt,hkt,ite_false] using h
    have hh := (head_eq_of_mem_star hl hlt).trans (head_eq_of_mem_star hk hkt).symm
    rw [←he] at hh
    exact Prod.ext he (step_injective (add_left_cancel hh))

lemma card_neighborSites (x : Site 4 n) : (neighborSites x).card=8 := by
  rw [neighborSites,card_image_of_injOn (oppositeEndpoint_injOn x)]
  exact_mod_cast star_card x

private lemma parity_oppositeEndpoint {k : ℕ} (x : Site 4 (doubleIndex k))
    {l : Link 4 (doubleIndex k)} (hl : l∈cutLinks {x}) :
    siteParity (oppositeEndpoint x l)=siteParity x+1 := by
  by_cases h : l.1=x
  · simp [oppositeEndpoint,h]
  · have hh := head_eq_of_mem_star hl h
    simp only [oppositeEndpoint,h,ite_false]
    rw [←hh,siteParity_add,siteParity_step]
    rw [add_assoc]
    have h2 : (1:ZMod 2)+1=0 := by decide
    rw [h2,add_zero]

private lemma parity_neighbor {k : ℕ} {x y : Site 4 (doubleIndex k)}
    (hy : y∈neighborSites x) : siteParity y=siteParity x+1 := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
  exact parity_oppositeEndpoint x hl

private lemma neighbor_ne {k : ℕ} {x y : Site 4 (doubleIndex k)}
    (hy : y∈neighborSites x) : y≠x := by
  intro h
  have hh := parity_neighbor hy
  have he : siteParity x+0=siteParity x+1 := by simpa only [h,add_zero] using hh
  exact zero_ne_one (add_left_cancel he)

private lemma disjoint_star_of_parity {k : ℕ} {x y : Site 4 (doubleIndex k)}
    (hxy : x≠y) (h : siteParity x=siteParity y) :
    Disjoint (cutLinks {x}) (cutLinks {y}) := by
  apply disjoint_left.mpr
  intro l hx hy
  by_cases ht : l.1=x
  · have he := head_eq_of_mem_star hy (ht.trans_ne hxy)
    have hh : siteParity y=siteParity x+1 := by rw [←he,siteParity_add,siteParity_step,ht]
    have h₀ : siteParity x+0=siteParity x+1 := by simpa only [add_zero,←h] using hh
    exact zero_ne_one (add_left_cancel h₀)
  · have he := head_eq_of_mem_star hx ht
    by_cases hty : l.1=y
    · have hh : siteParity x=siteParity y+1 := by rw [←he,siteParity_add,siteParity_step,hty]
      have h₀ : siteParity y+0=siteParity y+1 := by simpa only [add_zero,h] using hh
      exact zero_ne_one (add_left_cancel h₀)
    · exact hxy (he.symm.trans (head_eq_of_mem_star hy hty))

private lemma disjoint_stars_neighbors {k : ℕ} (x : Site 4 (doubleIndex k))
    {y z : Site 4 (doubleIndex k)} (hy : y∈neighborSites x) (hz : z∈neighborSites x)
    (hyz : y≠z) : Disjoint (cutLinks {y}) (cutLinks {z}) :=
  disjoint_star_of_parity hyz ((parity_neighbor hy).trans (parity_neighbor hz).symm)


/-- Insert a quaternion at the far endpoint of an oriented incoming row.
For a unit quaternion this is precisely the older gauge acting there. -/
def endpointRow (x : Site 4 n) (l : Link 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (q : ℍ) : ℍ :=
  if l.1=x then mean X l*q*quaternion (U l)⁻¹ else star (mean X l)*q*quaternion (U l)

lemma endpointRow_one (x : Site 4 n) (l : Link 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (hl : l∈cutLinks {x}) :
    endpointRow x l U X 1=boundaryCenterRow {x} U (mean X) l := by
  by_cases ht : l.1=x
  · subst x
    have htx : l.1∈({l.1}:Set (Site 4 n)) := by simp
    have hh := noBoth_singleton l.1 l htx
    simp only [endpointRow,boundaryCenterRow,htx,hh,ite_true,ite_false,mul_one]
  · have hh := head_eq_of_mem_star hl ht
    simp [endpointRow,boundaryCenterRow,ht,hh,star_mul,←quaternion_inv_star]

private lemma endpointRow_sub (x : Site 4 n) (l : Link 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (p q : ℍ) :
    endpointRow x l U X (p-q)=endpointRow x l U X p-endpointRow x l U X q := by
  unfold endpointRow
  split_ifs <;> simp [mul_sub,sub_mul]

private lemma norm_endpointRow (x : Site 4 n) (l : Link 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (p : ℍ) :
    ‖endpointRow x l U X p‖=‖mean X l‖*‖p‖ := by
  unfold endpointRow
  split_ifs <;> simp only [norm_mul,norm_quaternion,mul_one,norm_star]

private lemma endpointRow_rotateOld {k : ℕ} (x y : Site 4 (doubleIndex k))
    {l : Link 4 (doubleIndex k)} (hl : l∈cutLinks {x}) (hxy : y≠x)
    (U : Field (doubleIndex k)) (X : Field (doubleIndex (doubleIndex k))) (g : SU2) (p : ℍ) :
    endpointRow x l U (rotateOld y g X) p=
      endpointRow x l U X (if y=oppositeEndpoint x l then quaternion g*p else p) := by
  by_cases ht : l.1=x
  · subst x
    simp only [endpointRow,oppositeEndpoint,ite_true,mean_rotateOld,regionGauge,
      Set.mem_singleton_iff,Ne.symm hxy,ite_false,quaternion_one,one_mul]
    by_cases hh : l.1+step l.2=y
    · simp only [hh,ite_true,inv_inv,mul_assoc]
    · simp only [hh,Ne.symm hh,ite_false,inv_one,quaternion_one,mul_one]
  · have hh := head_eq_of_mem_star hl ht
    simp only [endpointRow,oppositeEndpoint,ht,ite_false,mean_rotateOld,regionGauge,
      Set.mem_singleton_iff,hh,Ne.symm hxy,inv_one,quaternion_one,mul_one]
    by_cases hy : l.1=y
    · simp only [hy,ite_true,star_mul,←quaternion_inv_star,inv_inv,mul_assoc]
    · simp only [hy,Ne.symm hy,ite_false,quaternion_one,one_mul]

/-- Alignment after replacing each neighboring rotation by its unnormalized
center divided by eight. This continuous expression includes zero centers. -/
def neighborCenter (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) : ℍ :=
  ∑l∈cutLinks {x},
    endpointRow x l U X ((1/8:ℝ) • center (oppositeEndpoint x l) U X)

def neighborDeficit (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) : ℝ :=
  8-‖neighborCenter x U X‖

@[fun_prop] lemma continuous_neighborDeficit (x : Site 4 n) :
    Continuous (fun p : Field n × Field (doubleIndex n)=>neighborDeficit x p.1 p.2) := by
  have h : Continuous (fun p : Field n × Field (doubleIndex n) => neighborCenter x p.1 p.2) := by
    unfold neighborCenter
    apply continuous_finsetSum
    intro l _
    unfold endpointRow
    split_ifs <;> fun_prop
  exact (continuous_const (y := (8:ℝ))).sub h.norm

private lemma neighborDeficit_rotateOld {k : ℕ} {x y : Site 4 (doubleIndex k)}
    (hy : y∈neighborSites x) (g : SU2) (U : Field (doubleIndex k))
    (X : Field (doubleIndex (doubleIndex k))) :
    neighborDeficit x U (rotateOld y g X)=neighborDeficit x U X := by
  unfold neighborDeficit
  apply congrArg (fun q : ℍ=>(8:ℝ)-‖q‖)
  unfold neighborCenter
  apply sum_congr rfl
  intro l hl
  let z := oppositeEndpoint x l
  have hz : z∈neighborSites x := mem_image_of_mem _ hl
  rw [endpointRow_rotateOld x y hl (neighbor_ne hy)]
  change endpointRow x l U X
    (if y=z then quaternion g*((1/8:ℝ) • center z U (rotateOld y g X)) else
      (1/8:ℝ) • center z U (rotateOld y g X))=_
  by_cases hyz : y=z
  · subst y
    rw [ite_eq_left rfl,center_rotateOld,mul_smul_comm,←mul_assoc,←quaternion_mul,
      mul_inv_cancel,quaternion_one,one_mul]
  · rw [ite_eq_right hyz,center_rotateOld_of_disjoint (disjoint_stars_neighbors x hy hz hyz)]

private lemma exists_unit_inner_eq_norm (p : ℍ) :
    ∃ a : ℍ, ‖a‖=1 ∧ ⟪a,p⟫_ℝ=‖p‖ := by
  by_cases hp : p=0
  · exact ⟨1,norm_one,by simp [hp]⟩
  · have hn := norm_pos_iff.mpr hp
    have hn' : 0<‖p‖⁻¹ := inv_pos.mpr hn
    refine ⟨‖p‖⁻¹ • p, ?_, ?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hn',inv_mul_cancel₀ hn.ne']
    · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,←mul_assoc,
        inv_mul_cancel₀ hn.ne',one_mul]


private lemma endpointRow_budget (x : Site 4 n) (l : Link 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (a : ℍ) (ha : ‖a‖=1) :
    1-⟪a,endpointRow x l U X 1⟫_ℝ ≤
      2*(1-⟪a,endpointRow x l U X ((1/8:ℝ) • center (oppositeEndpoint x l) U X)⟫_ℝ)
        +gaugeExcess (oppositeEndpoint x l) U X/4 := by
  let y := oppositeEndpoint x l
  let q := center y U X
  let b := gaugeExcess y U X
  let r := endpointRow x l U X 1
  let p := endpointRow x l U X ((1/8:ℝ) • q)
  let u := ‖mean X l‖
  let f := ‖q‖/8
  change 1-⟪a,r⟫_ℝ ≤ 2*(1-⟪a,p⟫_ℝ)+b/4
  have hf : f≤1 := by
    have h := starDeficit_nonneg y U X
    simp only [starDeficit] at h
    dsimp only [f,q]
    linarith
  have hf₀ : 0≤f := by positivity
  have hb : 0≤b := sub_nonneg.mpr ((le_abs_self _).trans (abs_pairing_le 1 q))
  have hu : u^2≤1 := by
    nlinarith only [norm_mean_le X l,norm_nonneg (mean X l),
      mul_nonneg (sub_nonneg.mpr (norm_mean_le X l)) (show 0≤1+u by positivity)]
  have hr : ‖r‖=u := by simp only [r,u,norm_endpointRow,norm_one,mul_one]
  have hp : ‖p‖=u*f := by
    simp only [p,u,f,norm_endpointRow,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<1/8)]
    ring
  have hgap : ‖(1:ℍ)-(1/8:ℝ) • q‖^2=(1-f)^2+b/4 := by
    rw [norm_sub_sq_real,norm_one,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ)<1/8),real_inner_smul_right]
    change (1:ℝ)^2-2*(1/8*pairing 1 q)+(1/8*‖q‖)^2=_
    dsimp only [f,b,gaugeExcess,q]
    ring
  have hdist : ‖r-p‖^2=u^2*((1-f)^2+b/4) := by
    rw [←endpointRow_sub,norm_endpointRow,mul_pow,hgap]
  have hcorr : ‖r-p‖^2+(1-‖r‖^2)/2≤1-‖p‖^2+b/4 := by
    rw [hr,hp,hdist]
    nlinarith only [hu,mul_nonneg (mul_nonneg hf₀ (sub_nonneg.mpr hf)) (sq_nonneg u),
      mul_nonneg hb (sub_nonneg.mpr hu)]
  have htri : ‖a-r‖≤‖a-p‖+‖r-p‖ := by
    simpa only [sub_add_sub_cancel,norm_sub_rev p r] using norm_add_le (a-p) (p-r)
  have hsq : ‖a-r‖^2≤2*‖a-p‖^2+2*‖r-p‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2,sq_nonneg (‖a-p‖-‖r-p‖)]
  rw [norm_sub_sq_real a r,norm_sub_sq_real a p,ha] at hsq
  linarith only [hcorr,hsq]

/-- The thermal angle is paid by the eight neighboring gauges. The
remaining deficit is a continuous, two-step expression in actual means. -/
theorem starDeficit_le_neighborDeficit (x : Site 4 n) (U : Field n)
    (X : Field (doubleIndex n)) :
    starDeficit x U X≤2*neighborDeficit x U X+
      (∑y∈neighborSites x,gaugeExcess y U X)/4 := by
  obtain ⟨a,ha,hp⟩ := exists_unit_inner_eq_norm (neighborCenter x U X)
  have haQ : ⟪a,center x U X⟫_ℝ≤‖center x U X‖ := by
    simpa only [ha,one_mul] using
      (le_abs_self _).trans (abs_real_inner_le_norm a (center x U X))
  have hsum := sum_le_sum (s:=cutLinks {x})
    (fun l _=>endpointRow_budget x l U X a ha)
  have hr :
      (∑l∈cutLinks {x},⟪a,endpointRow x l U X 1⟫_ℝ)=⟪a,center x U X⟫_ℝ := by
    rw [center_eq_sum_rows,inner_sum]
    exact sum_congr rfl (fun l hl=>by rw [endpointRow_one x l U X hl])
  have hp' :
      (∑l∈cutLinks {x},⟪a,endpointRow x l U X
        ((1/8:ℝ) • center (oppositeEndpoint x l) U X)⟫_ℝ)=‖neighborCenter x U X‖ := by
    rw [←hp,neighborCenter,inner_sum]
  have hB :
      (∑l∈cutLinks {x},gaugeExcess (oppositeEndpoint x l) U X)=
        (∑y∈neighborSites x,gaugeExcess y U X) := by
    rw [neighborSites,sum_image]
    exact oppositeEndpoint_injOn x
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_div,
    sum_const,nsmul_eq_mul,mul_one,star_card x,hr,hp',hB] at hsum
  unfold starDeficit neighborDeficit
  linarith only [hsum,haQ]


/-- The incoming links on which the two-step alignment mark uses path means. -/
def neighborStarLinks (x : Site 4 n) : Finset (Link 4 n) :=
  (neighborSites x).biUnion (fun y=>cutLinks {y})

lemma card_neighborStarLinks_le (x : Site 4 n) : (neighborStarLinks x).card≤64 := by
  calc
    _ ≤ ∑y∈neighborSites x,(cutLinks {y}).card := card_biUnion_le
    _ = 64 := by
      have h (y : Site 4 n) : (cutLinks {y}).card=8 := by exact_mod_cast star_card y
      simp only [h,sum_const,card_neighborSites,nsmul_eq_mul]
      decide

private lemma cutLinks_subset_neighborStarLinks (x : Site 4 n) :
    cutLinks {x}⊆neighborStarLinks x := by
  intro l hl
  refine mem_biUnion.mpr ⟨oppositeEndpoint x l,mem_image_of_mem _ hl,?_⟩
  rw [mem_cutLinks]
  by_cases ht : l.1=x
  · rw [oppositeEndpoint,ite_eq_left ht]
    intro hh
    have hr : l.1+step l.2 ∈ ({l.1+step l.2}:Set (Site 4 n)) := rfl
    exact noBoth_singleton _ l (hh.mpr hr) hr
  · rw [oppositeEndpoint,ite_eq_right ht]
    intro hh
    have htail : l.1∈({l.1}:Set (Site 4 n)) := rfl
    exact noBoth_singleton _ l htail (hh.mp htail)

private lemma one_sub_re_mul_le {p q : ℍ} (hp : ‖p‖≤1) (hq : ‖q‖≤1) :
    1-(p*q).re≤2*(1-p.re)+2*(1-q.re) := by
  have hp' := norm_sub_sq_real p (1:ℍ)
  have hq' := norm_sub_sq_real (star q) (1:ℍ)
  have hmul := norm_sub_sq_real p (star q)
  simp only [Quaternion.inner_def,star_one,star_star,mul_one,norm_one,norm_star,
    Quaternion.re_star] at hp' hq' hmul
  have ht : ‖p-star q‖≤‖p-(1:ℍ)‖+‖star q-(1:ℍ)‖ := by
    simpa only [sub_add_sub_cancel,norm_sub_rev (1:ℍ) (star q)] using
      norm_add_le (p-(1:ℍ)) ((1:ℍ)-star q)
  have hs : ‖p-star q‖^2≤2*‖p-(1:ℍ)‖^2+2*‖star q-(1:ℍ)‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (‖p-(1:ℍ)‖-‖star q-(1:ℍ)‖)]
  have hp₂ : ‖p‖^2≤(1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hq₂ : ‖q‖^2≤(1:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
  linarith only [hp',hq',hmul,hs,hp₂,hq₂]

private lemma endpointRow_re_loss (x : Site 4 n) (l : Link 4 n) (U : Field n)
    (X : Field (doubleIndex n)) (p : ℍ) (hp : ‖p‖≤1) :
    1-(endpointRow x l U X p).re≤2*(1-pairing (U l) (mean X l))+2*(1-p.re) := by
  have h (a b : ℍ) (ha : ‖a‖≤1) (hb : ‖b‖=1) :
      1-(a*p*b).re≤2*(1-(a*b).re)+2*(1-p.re) := by
    have hn : ‖b*a‖≤1 := by simpa only [norm_mul,hb,one_mul] using ha
    have hq := one_sub_re_mul_le hp hn
    have he : (p*(b*a)).re=(a*p*b).re := by
      rw [←mul_assoc,re_mul_swap (p*b) a,←mul_assoc]
    rw [he,re_mul_swap b a] at hq
    linarith only [hq]
  unfold endpointRow
  split_ifs
  · have he : (mean X l*quaternion (U l)⁻¹).re=pairing (U l) (mean X l) := by
      rw [quaternion_inv_star,pairing_eq_re]
      simpa only [star_mul,star_star] using
        (Quaternion.re_star (mean X l*star (quaternion (U l)))).symm
    simpa only [he] using
      h (mean X l) (quaternion (U l)⁻¹) (norm_mean_le X l) (norm_quaternion _)
  · simpa only [pairing_eq_re,re_mul_swap (star (mean X l)) (quaternion (U l))] using
      h (star (mean X l)) (quaternion (U l))
        (by simpa only [norm_star] using norm_mean_le X l) (norm_quaternion _)

/-- The two-step alignment deficit is paid by at most 64 actual incoming
link defects. This estimate includes all path-mean lengths. -/
theorem neighborDeficit_le_local_linkDefect {k : ℕ} (x : Site 4 (doubleIndex k))
    (U : Field (doubleIndex k)) (X : Field (doubleIndex (doubleIndex k))) :
    neighborDeficit x U X≤(9/4:ℝ)*
      ∑l∈neighborStarLinks x,(1-pairing (U l) (mean X l)) := by
  let d (l : Link 4 (doubleIndex k)) := 1-pairing (U l) (mean X l)
  have hd (l) : 0≤d l := sub_nonneg.mpr
    ((le_abs_self _).trans ((abs_pairing_le _ _).trans (norm_mean_le _ _)))
  have hcenter (y : Site 4 (doubleIndex k)) :
      1-(((1/8:ℝ) • center y U X : ℍ).re) =
        (∑l∈cutLinks {y},d l)/8 := by
    rw [Quaternion.re_smul]
    have hQ := pairing_center_eq_sum y U X
    simp only [pairing_one_eq_re] at hQ
    rw [hQ]
    simp only [d,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,star_card]
    ring
  have hrow (l : Link 4 (doubleIndex k)) :
      1-(endpointRow x l U X ((1/8:ℝ) • center (oppositeEndpoint x l) U X)).re≤
        2*d l+(∑e∈cutLinks {oppositeEndpoint x l},d e)/4 := by
    have hQ : ‖center (oppositeEndpoint x l) U X‖≤8 :=
      sub_nonneg.mp (starDeficit_nonneg _ U X)
    have hp : ‖(1/8:ℝ) • center (oppositeEndpoint x l) U X‖≤1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/8)]
      linarith
    have h := endpointRow_re_loss x l U X _ hp
    rw [hcenter] at h
    simpa only [d,show ∀ a : ℝ,2*(a/8)=a/4 from fun a=>by ring] using h
  have h := sum_le_sum (s:=cutLinks {x}) (fun l _=>hrow l)
  have hre : (neighborCenter x U X).re =
      ∑l∈cutLinks {x},(endpointRow x l U X ((1/8:ℝ) • center (oppositeEndpoint x l) U X)).re := by
    simp only [neighborCenter,←pairing_one_eq_re,pairing,inner_sum]
  have hsum : (∑l∈cutLinks {x},∑e∈cutLinks {oppositeEndpoint x l},d e)=
      ∑l∈neighborStarLinks x,d l := by
    rw [neighborStarLinks,sum_biUnion (fun y hy z hz hne=>disjoint_stars_neighbors x hy hz hne),
      neighborSites,sum_image]
    exact oppositeEndpoint_injOn x
  have hsub := sum_le_sum_of_subset_of_nonneg (cutLinks_subset_neighborStarLinks x)
    (fun l _ _=>hd l)
  have hnorm : (neighborCenter x U X).re≤‖neighborCenter x U X‖ := by
    rw [←pairing_one_eq_re]
    exact (le_abs_self _).trans (abs_pairing_le _ _)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_div,sum_const,nsmul_eq_mul,
    mul_one,star_card x,←hre,hsum] at h
  unfold neighborDeficit
  linarith only [h,hsub,hnorm]

lemma neighborDeficit_nonneg (x : Site 4 n) (U : Field n) (X : Field (doubleIndex n)) :
    0≤neighborDeficit x U X := by
  apply sub_nonneg.mpr
  unfold neighborCenter
  calc
    _ ≤ ∑l∈cutLinks {x},‖endpointRow x l U X
        ((1/8:ℝ) • center (oppositeEndpoint x l) U X)‖ := norm_sum_le _ _
    _ ≤ ∑_l∈cutLinks {x},(1:ℝ) := by
      apply sum_le_sum
      intro l _
      have hQ := sub_nonneg.mp (starDeficit_nonneg (oppositeEndpoint x l) U X)
      rw [norm_endpointRow,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/8:ℝ))]
      exact mul_le_one₀ (norm_mean_le X l) (by positivity) (by linarith)
    _ = 8 := by simp only [sum_const,nsmul_eq_mul,mul_one,star_card]

/-- The fixed-current normalized source comparison. It retains the
incoming density in both integrals. The exponent and constant are
independent of the lattice size, the current field, and the older prior. -/
theorem integral_starDeficit_le {k : ℕ} (x : Site 4 (doubleIndex k))
    {s t : ℝ} (hs : 0≤s) (ht : 0≤t) (ht' : t≤2) (U : Field (doubleIndex k))
    (W : C(Field (doubleIndex (doubleIndex k)),ℝ))
    (hW : ∀g X, W (gaugeAct g X)=W X) (hW₀ : ∀X,0≤W X) :
    (∫X, W X*density (doubleIndex k) s (U,X)*Real.exp (t*s*starDeficit x U X)) ≤
      Real.exp (32*t)*(∫X, W X*density (doubleIndex k) s (U,X)*
        Real.exp (2*t*s*neighborDeficit x U X)) := by
  let D := neighborSites x
  let F : C(Field (doubleIndex (doubleIndex k)),ℝ) :=
    ⟨fun X=>Real.exp (2*t*s*neighborDeficit x U X),by fun_prop⟩
  have hD (y) (hy : y∈D) (z) (hz : z∈D) (hyz : y≠z) :
      Disjoint (cutLinks {y}) (cutLinks {z}) := disjoint_stars_neighbors x hy hz hyz
  have hF (y) (hy : y∈D) (g X) : F (rotateOld y g X)=F X := by
    simp only [F,ContinuousMap.coe_mk,neighborDeficit_rotateOld hy]
  have h := integral_gaugeExcess_sum_le D hs
    (show 0≤t/4 by positivity) (show t/4≤1/2 by linarith) U W F hW hW₀ hD hF
    (fun X=> (Real.exp_pos _).le)
  rw [show D.card=8 from card_neighborSites x,Nat.cast_ofNat,
    show (16:ℝ)*(t/4)*8=32*t by ring] at h
  refine le_trans ?_ h
  have hi {f : Field (doubleIndex (doubleIndex k))→ℝ} (hf : Continuous f) :
      Integrable f := CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf
  have hcont : Continuous (fun X : Field (doubleIndex (doubleIndex k))=>
      ∑y∈D,gaugeExcess y U X) := by
    apply continuous_finsetSum
    intro y _
    fun_prop
  apply integral_mono (hi (by fun_prop)) (hi (by fun_prop))
  intro X
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hW₀ X) (density_pos _ _ _).le)
  simp only [F,ContinuousMap.coe_mk,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hstar := mul_le_mul_of_nonneg_left
    (starDeficit_le_neighborDeficit x U X) (mul_nonneg ht hs)
  change t*s*starDeficit x U X≤(t/4)*s*(∑y∈D,gaugeExcess y U X)+
    2*t*s*neighborDeficit x U X
  refine hstar.trans_eq ?_
  simp only [D]
  ring


section SelectedPosterior

open SU2WilsonAveragedRooted (RootIndex RootConfig rootedSection continuous_rootedSection)
open WilsonKernelGaugeOrbit (fillRoots continuous_fillRoots selectedWeight wilsonPrefix_gauge)
open WilsonRegionalMinimum (currentWeight wilsonPrefix wilsonPrefix_pos)

variable {k : ℕ}

private lemma integral_starDeficit_eq_turnWeight (x : Site 4 (doubleIndex k)) (s t : ℝ)
    (U : Field (doubleIndex k)) (W : C(Field (doubleIndex (doubleIndex k)),ℝ))
    (hW : ∀g X, W (gaugeAct g X)=W X) :
    (∫X, W X*density (doubleIndex k) s (U,X)*Real.exp (t*s*starDeficit x U X)) =
      ∫X, turnWeight x s W U X*Real.exp (t*s*starDeficit x U X) := by
  let F : C(Field (doubleIndex (doubleIndex k)),ℝ) :=
    ⟨fun X=>Real.exp (t*s*starDeficit x U X),by fun_prop⟩
  change (∫X,W X*density (doubleIndex k) s (U,X)*F X)=_
  rw [integral_olderGauge x s W hW U F]
  apply integral_congr_ae
  filter_upwards [] with X
  have hF (g : SU2) : F (rotateOld x g X)=F X := by
    simp only [F,ContinuousMap.coe_mk,starDeficit,center_rotateOld,norm_mul,norm_quaternion,one_mul]
  simp only [hF,integral_mul_const]
  change W X*exteriorWeight x s U X*(Z s (center x U X)*F X)=
    (W X*exteriorWeight x s U X*Z s (center x U X))*F X
  simp only [mul_assoc]

/-- The Laplace comparison for the complete two-kernel posterior after the
older gauge at the marked site has been integrated. On the right the
neighbor alignment mark is integrated under the original two kernels. Both
ratios have the same exact selected partition as denominator. -/
theorem selected_starDeficit_laplace_le (x : Site 4 (doubleIndex k))
    {s t : ℝ} (hs : 0≤s) (ht : 0≤t) (ht' : t≤2)
    (W : C(Field (doubleIndex (doubleIndex k)),ℝ))
    (hW : ∀g X,W (gaugeAct g X)=W X) (hW₀ : ∀X,0<W X)
    (V : Field k) (S : Finset (RootIndex k)) (u : RootConfig k)
    (M : C(Field (doubleIndex k),ℝ)) (hM : ∀U,0<M U) :
    let U := fun b=>rootedSection k V (fillRoots S u b)
    let A := fun b=>density k s (V,U b)*M (U b)
    let Z₀ := selectedWeight k s W V S M u
    ((∫b, A b*(∫X,turnWeight x s W (U b) X*Real.exp (t*s*starDeficit x (U b) X)))/Z₀) ≤
      Real.exp (32*t)*
        ((∫b, A b*(∫X,W X*density (doubleIndex k) s (U b,X)*
          Real.exp (2*t*s*neighborDeficit x (U b) X)))/Z₀) := by
  dsimp only
  let B := {i : RootIndex k // i∉S}→SU2
  let U : B→Field (doubleIndex k) := fun b=>rootedSection k V (fillRoots S u b)
  let A : B→ℝ := fun b=>density k s (V,U b)*M (U b)
  let X₀ := Field (doubleIndex (doubleIndex k))
  let f (b : B) (X : X₀) :=
    W X*density (doubleIndex k) s (U b,X)*Real.exp (t*s*starDeficit x (U b) X)
  let g (b : B) (X : X₀) :=
    W X*density (doubleIndex k) s (U b,X)*Real.exp (2*t*s*neighborDeficit x (U b) X)
  let Z₀ := selectedWeight k s W V S M u
  have hZ : 0<Z₀ := WilsonKernelGaugeOrbit.selectedWeight_pos k s W hW₀ V S M hM u
  simp_rw [←integral_starDeficit_eq_turnWeight x s t _ W hW]
  change ((∫b, A b * ∫X,f b X)/Z₀) ≤ Real.exp (32*t)*((∫b,A b*∫X,g b X)/Z₀)
  rw [←mul_div_assoc,←integral_const_mul]
  apply div_le_div_of_nonneg_right _ hZ.le
  have hU : Continuous U := (continuous_rootedSection k V).comp (continuous_fillRoots S u)
  have hA : Continuous A := by unfold A; fun_prop
  have hc {F : B→X₀→ℝ} (hF : Continuous (fun p : B×X₀=>F p.1 p.2)) :
      Continuous (fun b=>∫X,F b X) := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=(volume : Measure X₀))
        hF (s:=Set.univ) isCompact_univ)
  have hf : Continuous (fun p : B×X₀=>f p.1 p.2) := by unfold f; fun_prop
  have hg : Continuous (fun p : B×X₀=>g p.1 p.2) := by unfold g; fun_prop
  apply integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (hA.mul (hc hf)))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _
      (continuous_const.mul (hA.mul (hc hg))))
  intro b
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (integral_starDeficit_le x hs ht ht' (U b) W hW (fun X=>(hW₀ X).le))
    (mul_nonneg (density_pos _ _ _).le (hM _).le)

/-- The actual Wilson prefix at any history depth, with specified current
roots and next retained field. In particular the exact angular bound
charges no history-dependent factor at the calibrated width. -/
theorem wilson_selected_starDeficit_laplace_le (h : ℕ) (x : Site 4 (doubleIndex k))
    {β t : ℝ} (hβ : 0<β) (ht : 0≤t) (ht' : t≤2)
    (V : Field k) (S : Finset (RootIndex k)) (u : RootConfig k) :
    let s := 4*β
    let W := wilsonPrefix k h β
    let U := fun b=>rootedSection k V (fillRoots S u b)
    let A := fun b=>density k s (V,U b)
    let Z₀ := selectedWeight k s W V S 1 u
    ((∫b, A b*(∫X,turnWeight x s W (U b) X*Real.exp (t*s*starDeficit x (U b) X)))/Z₀) ≤
      Real.exp (32*t)*
        ((∫b, A b*(∫X,W X*density (doubleIndex k) s (U b,X)*
          Real.exp (2*t*s*neighborDeficit x (U b) X)))/Z₀) := by
  simpa only [ContinuousMap.one_apply,mul_one] using
    selected_starDeficit_laplace_le x (s:=4*β) (by positivity) ht ht'
      (wilsonPrefix k h β) (wilsonPrefix_gauge k h β) (wilsonPrefix_pos k h β)
      V S u 1 (fun _=>zero_lt_one)

end SelectedPosterior


section GaugeSlice

open SU2WilsonAveragedCenter (minusOne quaternion_minusOne)
open SU2WilsonAveragedLimit (mean_one)

private def incidentLink (x : Site 4 n) (i : Bool×Fin 4) : Link 4 n :=
  (if i.1 then x else x-step i.2,i.2)

private lemma incidentLink_mem (x : Site 4 n) (i : Bool×Fin 4) :
    incidentLink x i∈cutLinks {x} := by
  rw [mem_cutLinks]
  rcases i with ⟨b,μ⟩
  cases b
  · have hh : (x-step μ,μ).1+step (x-step μ,μ).2∈({x}:Set (Site 4 n)) := by simp
    exact fun h=>noBoth_singleton x _ (h.mpr hh) hh
  · have ht : (x,μ).1∈({x}:Set (Site 4 n)) := rfl
    exact fun h=>noBoth_singleton x _ ht (h.mp ht)

private lemma incidentLink_injective (x : Site 4 n) : Function.Injective (incidentLink x) := by
  rintro ⟨b,μ⟩ ⟨c,ν⟩ h
  have hμν : μ=ν := congrArg Prod.snd h
  subst ν
  cases b <;> cases c <;> try rfl
  · have ht : (x-step μ,μ).1∈({x}:Set (Site 4 n)) := congrArg Prod.fst h
    exact (noBoth_singleton x (x-step μ,μ) ht (by simp)).elim
  · have ht : (x-step μ,μ).1∈({x}:Set (Site 4 n)) := (congrArg Prod.fst h).symm
    exact (noBoth_singleton x (x-step μ,μ) ht (by simp)).elim

private lemma cutLinks_eq_image (x : Site 4 n) : cutLinks {x}=univ.image (incidentLink x) := by
  ext l
  constructor
  · intro hl
    by_cases ht : l.1=x
    · exact mem_image.mpr ⟨(true,l.2),mem_univ _,Prod.ext ht.symm rfl⟩
    · have hh := head_eq_of_mem_star hl ht
      exact mem_image.mpr ⟨(false,l.2),mem_univ _,Prod.ext
        (eq_sub_of_add_eq hh).symm rfl⟩
  · rintro hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact incidentLink_mem x i

private lemma sum_incidentLink {A : Type*} [AddCommMonoid A] (x : Site 4 n) (F : Link 4 n→A) :
    (∑l∈cutLinks {x},F l)=∑i : Bool×Fin 4,F (incidentLink x i) := by
  rw [cutLinks_eq_image,sum_image (incidentLink_injective x).injOn]

private lemma forall_neighborSites (x : Site 4 n) (P : Site 4 n→Prop)
    (h : ∀ i : Bool×Fin 4,P (oppositeEndpoint x (incidentLink x i))) :
    ∀y∈neighborSites x,P y := by
  intro y hy
  rw [neighborSites,cutLinks_eq_image,image_image] at hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact h i

private def sliceFlipped (x : Site 4 (doubleIndex 0)) : Prop :=
  (siteParity x=0 ∧ (x 0 = -1 ∨ x 0 = -2)) ∨ x= -step 0

private instance (x : Site 4 (doubleIndex 0)) : Decidable (sliceFlipped x) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def sliceSign (x : Site 4 (doubleIndex 0)) : ℤ :=
  if sliceFlipped x then -1 else 1

private def sliceGauge (x : Site 4 (doubleIndex 0)) : SU2 :=
  if sliceSign x = -1 then minusOne else 1

private def sliceField : Field (doubleIndex (doubleIndex 0)) :=
  gaugeAct (sliceGauge ∘ WilsonMaxwellBlock.lowerSite) 1

private lemma quaternion_sliceGauge (x : Site 4 (doubleIndex 0)) :
    quaternion (sliceGauge x)=(sliceSign x:ℍ) ∧
      quaternion (sliceGauge x)⁻¹=(sliceSign x:ℍ) := by
  by_cases h : sliceFlipped x <;>
    norm_num [sliceGauge,sliceSign,h,quaternion_one,quaternion_minusOne,quaternion_inv_star]

private lemma mean_sliceField (l : Link 4 (doubleIndex 0)) :
    mean sliceField l=((sliceSign l.1 * sliceSign (l.1+step l.2):ℤ):ℍ) := by
  rw [sliceField,mean_gauge,Function.comp_apply,Function.comp_apply,lowerSite_doubleSite,
    lowerSite_doubleSite,mean_one,(quaternion_sliceGauge _).1,(quaternion_sliceGauge _).2,
    mul_one,Int.cast_mul]

private def sliceCenter (x : Site 4 (doubleIndex 0)) : ℤ :=
  ∑i : Bool×Fin 4,sliceSign x *
    sliceSign (oppositeEndpoint x (incidentLink x i))

private lemma center_sliceField (x : Site 4 (doubleIndex 0)) :
    center x 1 sliceField=(sliceCenter x:ℍ) := by
  rw [center_eq_sum_rows,sum_incidentLink,sliceCenter,Int.cast_sum]
  apply sum_congr rfl
  rintro ⟨b,μ⟩ _
  cases b
  · have ht : (x-step μ,μ).1∉({x}:Set (Site 4 (doubleIndex 0))) := fun ht=>
      noBoth_singleton x (x-step μ,μ) ht (by simp)
    have ht' : (x-step μ,μ).1≠x := ht
    change boundaryCenterRow {x} 1 (mean sliceField) (x-step μ,μ)=_
    rw [show oppositeEndpoint x (incidentLink x (false,μ))=x-step μ by
      simpa only [oppositeEndpoint,incidentLink,Bool.false_eq_true,ite_false] using
        (ite_eq_right ht' :
          (if (x-step μ,μ).1=x then (x-step μ,μ).1+step μ else (x-step μ,μ).1)=_)]
    simp only [boundaryCenterRow,ht,ite_false,Pi.one_apply,inv_one,quaternion_one,
      one_mul,mean_sliceField,sub_add_cancel,Int.cast_mul,star_mul,star_intCast,
      Set.mem_singleton_iff,ite_true]
  · have ht : (x,μ).1∈({x}:Set (Site 4 (doubleIndex 0))) := rfl
    have hh := noBoth_singleton x (x,μ) ht
    change boundaryCenterRow {x} 1 (mean sliceField) (x,μ)=_
    simp only [boundaryCenterRow,ht,hh,ite_true,ite_false,Pi.one_apply,inv_one,
      quaternion_one,mul_one,mean_sliceField,oppositeEndpoint,incidentLink]

private lemma sliceCenter_zero : sliceCenter 0=6 := by decide +kernel

private lemma sliceCenter_neighbors (i : Bool×Fin 4) :
    sliceCenter (oppositeEndpoint 0 (incidentLink 0 i))=6 ∨
      sliceCenter (oppositeEndpoint 0 (incidentLink 0 i))=8 := by
  rcases i with ⟨b,μ⟩
  cases b <;> fin_cases μ <;> decide +kernel

set_option maxRecDepth 4096 in
/-- At a joint maximum of the eight neighboring incoming gauge factors,
the middle star may have a strictly positive deficit even on a pure gauge
and with all path means of unit length. This is a statement about the
older gauge slice with its exterior held fixed. -/
theorem exists_flat_slice_alignment_deficit :
    ∃ X : Field (doubleIndex (doubleIndex 0)),
      (∃ g, X=gaugeAct g 1) ∧
      (∀l,‖mean X l‖=1) ∧
      (∀y∈neighborSites (0:Site 4 (doubleIndex 0)),gaugeExcess y 1 X=0) ∧
      starDeficit 0 1 X=2 := by
  refine ⟨sliceField,⟨sliceGauge ∘ WilsonMaxwellBlock.lowerSite,rfl⟩,?_,?_,?_⟩
  · intro l
    rw [mean_sliceField,Int.cast_mul,norm_mul]
    unfold sliceSign
    split_ifs <;> simp
  · apply forall_neighborSites (0:Site 4 (doubleIndex 0))
    intro i
    have hc := sliceCenter_neighbors i
    unfold gaugeExcess
    rw [center_sliceField]
    rcases hc with hc|hc <;>
      rw [hc,←Quaternion.coe_intCast,Quaternion.norm_coe,pairing_eq_re,
        quaternion_one,one_mul,Quaternion.re_star,Quaternion.re_coe] <;> norm_num
  · unfold starDeficit
    rw [center_sliceField,sliceCenter_zero,←Quaternion.coe_intCast,Quaternion.norm_coe]
    norm_num

end GaugeSlice

end Mettapedia.QuantumTheory.YangMills.WilsonIncomingGaugeMoments
