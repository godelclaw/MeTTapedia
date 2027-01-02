import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLocalStability

/-!
# Extensive classical stability of actual averaged Wilson histories

Set `delta = 2^(-200)`, `C = 2^32+48` and
`N = exp(140) * StrongCouplingCrossing.exponentialVolumeBound 4 1`.
For every `alpha > 0`, the explicit positive coefficient

`kappa(alpha) = alpha*delta / (48*N*(alpha+C))`

precedes every volume, depth, retained field and actual stochastic history:

`kappa(alpha) * Scoarse(V) <= H_alpha(V,h)`.

There is no retained small-field premise and no truncation of the coarse
action. The attained classical minimum and absolute generated cost divided
by positive beta inherit the comparison.

The proof uses a monotone variational envelope between half the weighted
Wilson action and the full action. Nested plateau cores contain every
local control ball. Tapers grow by `3/2`; the actual one-step losses are
bounded by `1 + (1/4)(4/9)^j`. A small local endpoint budget bootstraps
through every actual soft step, with amplification at most two. Large
budgets pay the bounded retained plaquette. All action and soft masks
have original physical radius at most seventy, giving the explicit
volume- and depth-independent overlap `N`.

The envelopes are comparison certificates. The density, path means,
normalized kernels and generated priors are unchanged. No relative
identity-reference Haar entropy estimate is asserted. In particular this
does not give a volume-independent finite-beta threshold for the normalized
generated free energy, a spatial covariance bound, entrance or a continuum
construction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedClassical SU2WilsonAveragedPaths SU2WilsonAveragedCurvature SU2WilsonAveragedDissipation
open SU2WilsonBlockIntegration WilsonWeightedAction WilsonLatticeWindows SU2WilsonAveragedLaplace SU2WilsonAveragedBlock SU2WilsonAveragedLimit

def localHistoryYoung : ℝ:=(2:ℝ)^32
def localHistoryRadius : ℝ:=1/(2:ℝ)^200
def localHistorySoft : ℝ:=localHistoryYoung+48

def historyPlateauWeight (n j : ℕ) (c : Site 4 n) : Site 4 (scaleIndex n j) → ℝ:=
  fun x=>(plateauWindow (scaleIndex n j) (localControlRadius 2 1 64 j) (localTaperWidth 1 j)
    (x-scaleSite n j c))^2

def localHistoryEnvelope (n j : ℕ) (c : Site 4 n) (U : Field (scaleIndex n j)) : ℝ:=
  localEnvelope localHistoryYoung (historyPlateauWeight n j c) U

lemma historyPlateauWeight_nonneg (n j : ℕ) (c : Site 4 n) (x : Site 4 (scaleIndex n j)) :
    0≤historyPlateauWeight n j c x:=sq_nonneg _
lemma historyPlateauWeight_le_one (n j : ℕ) (c : Site 4 n) (x : Site 4 (scaleIndex n j)) :
    historyPlateauWeight n j c x≤1 := by
  have h0:=plateauWindow_nonneg (scaleIndex n j) (localControlRadius 2 1 64 j) (localTaperWidth 1 j)
    (x-scaleSite n j c)
  have h1:=plateauWindow_le_one (scaleIndex n j) (localControlRadius 2 1 64 j) (localTaperWidth 1 j)
    (x-scaleSite n j c)
  change (plateauWindow _ _ _ _)^2≤1
  nlinarith only [h0,h1]

lemma localHistoryEnvelope_bounds (n j : ℕ) (c : Site 4 n) (U : Field (scaleIndex n j)) :
    (1/2:ℝ)*weightedWilsonAction U (fun p=>historyPlateauWeight n j c p.1)≤localHistoryEnvelope n j c U ∧
      localHistoryEnvelope n j c U≤weightedWilsonAction U (fun p=>historyPlateauWeight n j c p.1) :=
  localEnvelope_bounds (by norm_num [localHistoryYoung]) _ (historyPlateauWeight_nonneg n j c)
    (historyPlateauWeight_le_one n j c) U

lemma localHistoryEnvelope_nonneg (n j : ℕ) (c : Site 4 n) (U : Field (scaleIndex n j)) :
    0≤localHistoryEnvelope n j c U :=
  (mul_nonneg (by norm_num : (0:ℝ)≤1/2)
    (sum_nonneg (fun p _=>mul_nonneg (historyPlateauWeight_nonneg n j c p.1) (potential_bounds _).1))).trans
    (localHistoryEnvelope_bounds n j c U).1

lemma historyPlateauWeight_succ (n j : ℕ) (c : Site 4 n) :
    historyPlateauWeight n (j+1) c=
      fun x=>(plateauWindow (doubleIndex (scaleIndex n j))
        (2*localControlRadius 2 1 64 j+2*localTaperWidth 1 j+64) ((3/2)*localTaperWidth 1 j)
        (x-doubleSite (scaleSite n j c)))^2 := by
  funext x
  simp only [historyPlateauWeight,localControlRadius_succ,localTaperWidth_succ,scaleSite_succ]
  rfl

lemma localTaperWidth_le_fine_side (n j : ℕ) :
    localTaperWidth 1 j≤(doubleIndex (scaleIndex n j)+3:ℝ) := by
  have hpow : (3/2:ℝ)^j≤(2:ℝ)^j:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hside : (doubleIndex (scaleIndex n j)+3:ℝ)=(2:ℝ)^(j+1)*(n+3:ℝ) := by
    exact_mod_cast scaleIndex_side n (j+1)
  rw [hside]
  unfold localTaperWidth
  have hn : 0≤(n:ℝ):=Nat.cast_nonneg n
  have hp : 0≤(2:ℝ)^j:=by positivity
  rw [pow_succ]
  nlinarith only [hpow,hn,hp]

lemma localHistory_error_small :
    2*((2:ℝ)^72*Real.sqrt localHistoryRadius+(2:ℝ)^22/localHistoryYoung)≤1/4 := by
  have hsqrt : Real.sqrt localHistoryRadius≤1/(2:ℝ)^100 :=
    (Real.sqrt_le_left (by positivity)).mpr (by norm_num [localHistoryRadius])
  norm_num [localHistoryYoung] at *
  nlinarith only [hsqrt]

lemma localHistory_error_le (j : ℕ) :
    2*((2:ℝ)^72*Real.sqrt localHistoryRadius+(2:ℝ)^22/localHistoryYoung)/(localTaperWidth 1 j)^2≤
      (1/4:ℝ)*(4/9:ℝ)^j := by
  have hz:=local_squared_slope 1 j
  simp only [zpow_neg,zpow_ofNat,one_pow,div_one] at hz
  rw [div_eq_mul_inv,hz]
  exact mul_le_mul_of_nonneg_right localHistory_error_small (by positivity)

lemma localHistory_step (n j : ℕ) (c : Site 4 n) (U : Field (scaleIndex n (j+1)))
    (V : Field (scaleIndex n j))
    (hlocal : 2*localHistoryEnvelope n (j+1) c U≤localHistoryRadius) :
    localHistoryEnvelope n j c V≤(1+(1/4:ℝ)*(4/9:ℝ)^j)*localHistoryEnvelope n (j+1) c U+
      localHistorySoft*localSoftPenalty (historyPlateauWeight n j c) V U := by
  have hs:=localEnvelope_nested_step (by norm_num [localHistoryYoung] : 24576≤localHistoryYoung)
    U V (localControlRadius_nonneg (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1)
      (by norm_num : (0:ℝ)≤64) j) (localTaperWidth_pos (by norm_num : (0:ℝ)<1) j)
    (localTaperWidth_le_fine_side n j) (scaleSite n j c)
    (by norm_num [localHistoryRadius] : 0≤localHistoryRadius) (by simp only [localHistoryRadius,le_refl])
    (by simpa only [localHistoryEnvelope,historyPlateauWeight_succ] using hlocal)
  have he:=mul_le_mul_of_nonneg_right (localHistory_error_le j) (localHistoryEnvelope_nonneg n (j+1) c U)
  have hD:=weightedCoherentReserve_nonneg U
    (w:=plateauPlaquetteWeight (scaleIndex n j) (localControlRadius 2 1 64 j)
      (localTaperWidth 1 j) (scaleSite n j c)) (fun _=>sq_nonneg _)
  rw [←historyPlateauWeight_succ] at hs
  change localHistoryEnvelope n j c V+(1/4:ℝ)*_≤
    (1+2*((2:ℝ)^72*Real.sqrt localHistoryRadius+(2:ℝ)^22/localHistoryYoung)/(localTaperWidth 1 j)^2)*
      localHistoryEnvelope n (j+1) c U+localHistorySoft*localSoftPenalty (historyPlateauWeight n j c) V U at hs
  nlinarith only [hs,he,hD]

/-- Every actual local soft mismatch along the nested profile is retained. -/
def localHistoryPenalty (n : ℕ) (c : Site 4 n) : (j : ℕ) → Field n → History n j → ℝ
  | 0,V,h=>localSoftPenalty (historyPlateauWeight n 0 c) V h
  | j+1,V,h=>localSoftPenalty (historyPlateauWeight n (j+1) c) (finestField n j h.2) h.1+
    localHistoryPenalty n c j V h.2

lemma localSoftPenalty_nonneg {n : ℕ} (a : Site 4 n → ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    0≤localSoftPenalty a V U := sum_nonneg (fun _ _=>by split_ifs <;> first | exact softGap_nonneg _ _ _ | rfl)

lemma localHistoryPenalty_nonneg (n : ℕ) (c : Site 4 n) : ∀j (V : Field n) (h : History n j),
    0≤localHistoryPenalty n c j V h := by
  intro j
  induction j with
  | zero=>intro V h;exact localSoftPenalty_nonneg _ _ _
  | succ j ih=>intro V h;exact add_nonneg (localSoftPenalty_nonneg _ _ _) (ih V h.2)

def localHistoryBudget (n j : ℕ) (c : Site 4 n) (p : Field n × History n j) : ℝ:=
  localHistoryEnvelope n (j+1) c (finestField n j p.2)+localHistorySoft*localHistoryPenalty n c j p.1 p.2

lemma localHistoryBudget_nonneg (n j : ℕ) (c : Site 4 n) (p : Field n × History n j) :
    0≤localHistoryBudget n j c p :=
  add_nonneg (localHistoryEnvelope_nonneg _ _ _ _)
    (mul_nonneg (by unfold localHistorySoft localHistoryYoung;positivity) (localHistoryPenalty_nonneg _ _ _ _ _))

lemma finestEnvelope_le_budget (n j : ℕ) (c : Site 4 n) (p : Field n × History n j) :
    localHistoryEnvelope n (j+1) c (finestField n j p.2)≤localHistoryBudget n j c p := by
  unfold localHistoryBudget
  exact le_add_of_nonneg_right (mul_nonneg (by unfold localHistorySoft localHistoryYoung;positivity)
    (localHistoryPenalty_nonneg _ _ _ _ _))

def localHistoryAmplification (j : ℕ) : ℝ:=2-(4/9:ℝ)^j
lemma localHistoryAmplification_one_le (j : ℕ) : 1≤localHistoryAmplification j := by
  have h:=pow_le_one₀ (by norm_num : (0:ℝ)≤4/9) (by norm_num : (4/9:ℝ)≤1) (n:=j)
  unfold localHistoryAmplification
  linarith only [h]
lemma localHistoryAmplification_le_two (j : ℕ) : localHistoryAmplification j≤2 := by
  unfold localHistoryAmplification
  linarith only [pow_nonneg (by norm_num : (0:ℝ)≤4/9) j]
lemma localHistoryAmplification_step (j : ℕ) :
    localHistoryAmplification j*(1+(1/4:ℝ)*(4/9:ℝ)^j)≤localHistoryAmplification (j+1) := by
  have hp : 0≤(4/9:ℝ)^j:=by positivity
  unfold localHistoryAmplification
  rw [pow_succ]
  nlinarith only [hp,sq_nonneg ((4/9:ℝ)^j)]


lemma localHistoryBudget_succ (n j : ℕ) (c : Site 4 n) (V : Field n) (h : History n (j+1)) :
    localHistoryBudget n (j+1) c (V,h)=
      localHistoryEnvelope n (j+2) c h.1+
        localHistorySoft*localSoftPenalty (historyPlateauWeight n (j+1) c) (finestField n j h.2) h.1+
        localHistoryBudget n j c (V,h.2)-localHistoryEnvelope n (j+1) c (finestField n j h.2) := by
  simp only [localHistoryBudget,localHistoryPenalty,finestField]
  ring

/-- Small local history cost propagates through every actual stochastic elimination step. -/
theorem local_history_bootstrap (n : ℕ) (c : Site 4 n) : ∀j (p : Field n × History n j),
    2*localHistoryAmplification (j+1)*localHistoryBudget n j c p≤localHistoryRadius →
      localHistoryEnvelope n 0 c p.1≤localHistoryAmplification (j+1)*localHistoryBudget n j c p := by
  intro j
  induction j with
  | zero=>
    intro p hcap
    let S:=localHistoryEnvelope n 1 c p.2
    let B:=localHistoryBudget n 0 c p
    have hSB : S≤B:=finestEnvelope_le_budget n 0 c p
    have hnB : 0≤B:=localHistoryBudget_nonneg n 0 c p
    have hAmp : localHistoryAmplification 1=(14/9:ℝ):=by norm_num [localHistoryAmplification]
    have hS : 2*S≤localHistoryRadius:=by
      rw [hAmp] at hcap
      change 2*(14/9:ℝ)*B≤localHistoryRadius at hcap
      linarith only [hcap,hSB,hnB]
    have hs:=localHistory_step n 0 c p.2 p.1 hS
    have he : B=S+localHistorySoft*localSoftPenalty (historyPlateauWeight n 0 c) p.1 p.2:=rfl
    change localHistoryEnvelope n 0 c p.1≤(1+(1/4:ℝ)*(4/9:ℝ)^0)*S+
      localHistorySoft*localSoftPenalty (historyPlateauWeight n 0 c) p.1 p.2 at hs
    rw [hAmp]
    change localHistoryEnvelope n 0 c p.1≤(14/9:ℝ)*B
    norm_num only [pow_zero,mul_one] at hs
    nlinarith only [hs,he,hSB,hnB]
  | succ j ih=>
    intro p hcap
    let S:=localHistoryEnvelope n (j+2) c p.2.1
    let T:=localHistoryEnvelope n (j+1) c (finestField n j p.2.2)
    let B:=localHistoryBudget n (j+1) c p
    let Bt:=localHistoryBudget n j c (p.1,p.2.2)
    let r : ℝ:=(1/4:ℝ)*(4/9:ℝ)^(j+1)
    have hnB : 0≤B:=localHistoryBudget_nonneg n (j+1) c p
    have hSB : S≤B:=finestEnvelope_le_budget n (j+1) c p
    have hAmp:=mul_le_mul_of_nonneg_right (localHistoryAmplification_one_le (j+2)) hnB
    have hB : 2*B≤localHistoryRadius:=by
      change 2*localHistoryAmplification (j+2)*B≤localHistoryRadius at hcap
      linarith only [hcap,hAmp]
    have hS : 2*S≤localHistoryRadius:=by linarith only [hSB,hB]
    have hs:=localHistory_step n (j+1) c p.2.1 (finestField n j p.2.2) hS
    change T≤(1+r)*S+localHistorySoft*
      localSoftPenalty (historyPlateauWeight n (j+1) c) (finestField n j p.2.2) p.2.1 at hs
    have he : B=S+localHistorySoft*
        localSoftPenalty (historyPlateauWeight n (j+1) c) (finestField n j p.2.2) p.2.1+Bt-T:=
      localHistoryBudget_succ n j c p.1 p.2
    have hr : 0≤r:=by dsimp only [r];positivity
    have hpaidS:=mul_le_mul_of_nonneg_left hSB hr
    have htail : Bt≤(1+r)*B:=by nlinarith only [hs,he,hpaidS]
    have hpaid : localHistoryAmplification (j+1)*Bt≤localHistoryAmplification (j+2)*B := by
      calc
        _≤localHistoryAmplification (j+1)*((1+r)*B):=
          mul_le_mul_of_nonneg_left htail ((by norm_num : (0:ℝ)≤1).trans (localHistoryAmplification_one_le _))
        _=(localHistoryAmplification (j+1)*(1+r))*B:=by ring
        _≤_:=mul_le_mul_of_nonneg_right (localHistoryAmplification_step (j+1)) hnB
    have htailcap : 2*localHistoryAmplification (j+1)*Bt≤localHistoryRadius:=by
      change 2*localHistoryAmplification (j+2)*B≤localHistoryRadius at hcap
      linarith only [hpaid,hcap]
    exact (ih (p.1,p.2.2) htailcap).trans hpaid

theorem local_history_envelope_le_twice_budget (n j : ℕ) (c : Site 4 n) (p : Field n × History n j)
    (hB : localHistoryBudget n j c p≤localHistoryRadius/4) :
    localHistoryEnvelope n 0 c p.1≤2*localHistoryBudget n j c p := by
  have hpaid:=mul_le_mul_of_nonneg_right (localHistoryAmplification_le_two (j+1))
    (localHistoryBudget_nonneg n j c p)
  have hcap : 2*localHistoryAmplification (j+1)*localHistoryBudget n j c p≤localHistoryRadius:=by
    linarith only [hpaid,hB]
  exact (local_history_bootstrap n c j p hcap).trans hpaid

lemma historyPlateauWeight_center (n j : ℕ) (c : Site 4 n) :
    historyPlateauWeight n j c (scaleSite n j c)=1 := by
  rw [historyPlateauWeight,sub_self,plateauWindow_eq_one (localTaperWidth_pos (by norm_num : (0:ℝ)<1) j)]
  · norm_num
  · intro μ
    simpa only [Pi.zero_apply,map_zero,norm_zero] using
      localControlRadius_nonneg (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤64) j

lemma plaquette_le_twice_localEnvelope {n : ℕ} (U : Field n) (p : Plaquette 4 n) :
    potential (holonomy (fun i=>U (linkAt p i)))≤2*localHistoryEnvelope n 0 p.1 U := by
  have h1:=single_le_sum (s:=(univ : Finset (Plaquette 4 n)))
    (f:=fun q=>historyPlateauWeight n 0 p.1 q.1*potential (holonomy (fun i=>U (linkAt q i))))
    (a:=p) (fun q _=>mul_nonneg (historyPlateauWeight_nonneg n 0 p.1 q.1) (potential_bounds _).1) (mem_univ p)
  rw [show historyPlateauWeight n 0 p.1 p.1=1 from historyPlateauWeight_center n 0 p.1,one_mul] at h1
  change potential (holonomy (fun i=>U (linkAt p i)))≤
    weightedWilsonAction U (fun q=>historyPlateauWeight n 0 p.1 q.1) at h1
  have h2:=(localHistoryEnvelope_bounds n 0 p.1 U).1
  change (1/2:ℝ)*weightedWilsonAction U _≤_ at h2
  have h3 : (1/2:ℝ)*potential (holonomy (fun i=>U (linkAt p i)))≤localHistoryEnvelope n 0 p.1 U :=
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1/2)).trans h2
  linarith only [h3]

attribute [local irreducible] localHistoryRadius

/-- A large local budget pays the bounded retained plaquette; every small budget bootstraps. -/
theorem local_history_plaquette_payment (n j : ℕ) (p : Field n × History n j) (q : Plaquette 4 n) :
    localHistoryRadius*potential (holonomy (fun i=>p.1 (linkAt q i)))≤8*localHistoryBudget n j q.1 p := by
  by_cases hsmall : localHistoryBudget n j q.1 p≤localHistoryRadius/4
  · have h1:=plaquette_le_twice_localEnvelope p.1 q
    have h2:=local_history_envelope_le_twice_budget n j q.1 p hsmall
    have hb:=localHistoryBudget_nonneg n j q.1 p
    have hδ0 : 0≤localHistoryRadius:=by norm_num [localHistoryRadius]
    have hδ2 : localHistoryRadius≤2:=by norm_num [localHistoryRadius]
    have hpaid:=mul_le_mul_of_nonneg_left (by linarith only [h1,h2] :
      potential (holonomy (fun i=>p.1 (linkAt q i)))≤4*localHistoryBudget n j q.1 p) hδ0
    have hcoef:=mul_le_mul_of_nonneg_right hδ2 hb
    nlinarith only [hpaid,hcoef]
  · have hp:=mul_le_mul_of_nonneg_left (potential_bounds (holonomy (fun i=>p.1 (linkAt q i)))).2
      (by norm_num [localHistoryRadius] : 0≤localHistoryRadius)
    have hb : localHistoryRadius/4<localHistoryBudget n j q.1 p:=lt_of_not_ge hsmall
    nlinarith only [hp,hb]


def localHistoryOverlap : ℝ:=Real.exp 140*exponentialVolumeBound 4 1
lemma localHistoryOverlap_pos : 0<localHistoryOverlap:=
  mul_pos (Real.exp_pos _) exponentialVolumeBound_four_pos

lemma historyPlateauRadius_le (j : ℕ) :
    localControlRadius 2 1 64 j+localTaperWidth 1 j+1≤70*(2:ℝ)^j := by
  have hb : 0≤localTaperWidth 1 j:=(localTaperWidth_pos (by norm_num : (0:ℝ)<1) j).le
  unfold localControlRadius
  nlinarith only [hb]

lemma historyPlateauWeight_support_dist (n j : ℕ) (c : Site 4 n) (x : Site 4 (scaleIndex n j))
    (hx : 0<historyPlateauWeight n j c x) :
    dist ((x,0) : Link 4 (scaleIndex n j)) (scaleAnchor j ((c,0) : Link 4 n))≤70*(2:ℝ)^j := by
  have h0:=plateauWindow_nonneg (scaleIndex n j) (localControlRadius 2 1 64 j) (localTaperWidth 1 j)
    (x-scaleSite n j c)
  change 0<(plateauWindow _ _ _ (x-scaleSite n j c))^2 at hx
  have hphi : 0<plateauWindow (scaleIndex n j) (localControlRadius 2 1 64 j) (localTaperWidth 1 j)
      (x-scaleSite n j c):=by nlinarith only [h0,hx]
  have hd:=plateauWindow_support_dist
    (localControlRadius_nonneg (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1)
      (by norm_num : (0:ℝ)≤64) j) (localTaperWidth_pos (by norm_num : (0:ℝ)<1) j)
    x (scaleSite n j c) hphi
  rw [scaleAnchor_eq_scaleSite]
  linarith only [hd,historyPlateauRadius_le j]

lemma historyLinkSupport_dist (n j : ℕ) (c : Site 4 n) (l : Link 4 (scaleIndex n j))
    (hl : l∈weightedLinkSupport (historyPlateauWeight n j c)) :
    dist l (scaleAnchor j ((c,0) : Link 4 n))≤70*(2:ℝ)^j := by
  obtain ⟨_,p,hp,hlp⟩:=mem_filter.mp hl
  obtain ⟨i,_,hi⟩:=mem_image.mp hlp
  have hn:=plateauWindow_nonneg (scaleIndex n j) (localControlRadius 2 1 64 j) (localTaperWidth 1 j)
    (p.1-scaleSite n j c)
  have hp0 : 0<historyPlateauWeight n j c p.1:=
    lt_of_le_of_ne (historyPlateauWeight_nonneg n j c p.1) (Ne.symm hp)
  change 0<(plateauWindow _ _ _ (p.1-scaleSite n j c))^2 at hp0
  have hphi : 0<plateauWindow (scaleIndex n j) (localControlRadius 2 1 64 j) (localTaperWidth 1 j)
      (p.1-scaleSite n j c):=by nlinarith only [hn,hp0]
  have hd:=plateauWindow_support_dist
    (localControlRadius_nonneg (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1)
      (by norm_num : (0:ℝ)≤64) j) (localTaperWidth_pos (by norm_num : (0:ℝ)<1) j)
    p.1 (scaleSite n j c) hphi
  have hi1 : dist (linkAt p i) (linkAt p 0)≤1:=
    (Mettapedia.Combinatorics.PolymerGas.dist_le_polymerDiam
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩) (mem_image.mpr ⟨0,mem_univ _,rfl⟩)).trans (diam_support_le p)
  have he : dist (linkAt p 0) (scaleAnchor j ((c,0) : Link 4 n))=
      dist ((p.1,0) : Link 4 (scaleIndex n j)) (scaleSite n j c,0) := by
    rw [scaleAnchor_eq_scaleSite]
    rfl
  have ht:=dist_triangle (linkAt p i) (linkAt p 0) (scaleAnchor j ((c,0) : Link 4 n))
  rw [he,hi] at ht
  rw [hi] at hi1
  linarith only [hd,hi1,ht,historyPlateauRadius_le j]

lemma historyPlateauWeight_sum_le (n j : ℕ) (x : Site 4 (scaleIndex n j)) :
    (∑c : Site 4 n,historyPlateauWeight n j c x)≤localHistoryOverlap := by
  have h:=scaled_local_weight_sum_le n j ((x,0) : Link 4 (scaleIndex n j))
    (fun c=>historyPlateauWeight n j c x) (fun c=>historyPlateauWeight_le_one n j c x)
    (R:=70) (fun c hc=>historyPlateauWeight_support_dist n j c x hc)
  norm_num only [show (2:ℝ)*70=140 by norm_num] at h
  exact h

lemma historyLinkMask_sum_le (n j : ℕ) (l : Link 4 (scaleIndex n j)) :
    (∑c : Site 4 n,if l∈weightedLinkSupport (historyPlateauWeight n j c) then (1:ℝ) else 0)≤localHistoryOverlap := by
  have h:=scaled_local_weight_sum_le n j l
    (fun c=>if l∈weightedLinkSupport (historyPlateauWeight n j c) then (1:ℝ) else 0)
    (fun c=>by split_ifs <;> norm_num) (R:=70) (by
      intro c hc
      split_ifs at hc with hl
      · exact historyLinkSupport_dist n j c l hl
      · norm_num at hc)
  norm_num only [show (2:ℝ)*70=140 by norm_num] at h
  exact h

lemma sum_localHistoryEnvelope_le (n j : ℕ) (U : Field (scaleIndex n j)) :
    (∑c : Site 4 n,localHistoryEnvelope n j c U)≤
      localHistoryOverlap*SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n j) U := by
  have h1:=sum_le_sum (fun c (_ : c∈(univ : Finset (Site 4 n)))=>(localHistoryEnvelope_bounds n j c U).2)
  simp only [weightedWilsonAction] at h1
  rw [sum_comm] at h1
  simp only [←sum_mul] at h1
  have h2:=sum_le_sum (s:=(univ : Finset (Plaquette 4 (scaleIndex n j))))
    (fun p _=>mul_le_mul_of_nonneg_right (historyPlateauWeight_sum_le n j p.1) (potential_bounds (holonomy (fun i=>U (linkAt p i)))).1)
  simp only [←mul_sum] at h2
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at h2
  exact h1.trans h2

lemma sum_localSoftPenalty_le (n j : ℕ) (V : Field (scaleIndex n j)) (U : Field (scaleIndex n (j+1))) :
    (∑c : Site 4 n,localSoftPenalty (historyPlateauWeight n j c) V U)≤localHistoryOverlap*softPenalty V U := by
  have he (c : Site 4 n) (l : Link 4 (scaleIndex n j)) :
      (if l∈weightedLinkSupport (historyPlateauWeight n j c) then softGap V U l else 0)=
      (if l∈weightedLinkSupport (historyPlateauWeight n j c) then (1:ℝ) else 0)*softGap V U l := by
    split_ifs <;> ring
  unfold localSoftPenalty
  rw [sum_comm]
  simp_rw [he,←sum_mul]
  unfold softPenalty
  rw [mul_sum]
  exact sum_le_sum (fun l _=>mul_le_mul_of_nonneg_right (historyLinkMask_sum_le n j l) (softGap_nonneg V U l))

lemma sum_localHistoryPenalty_le (n : ℕ) : ∀j (p : Field n × History n j),
    (∑c : Site 4 n,localHistoryPenalty n c j p.1 p.2)≤localHistoryOverlap*historyPenalty n j p := by
  intro j
  induction j with
  | zero=>intro p;exact sum_localSoftPenalty_le n 0 p.1 p.2
  | succ j ih=>
    intro p
    simp only [localHistoryPenalty,sum_add_distrib]
    have h:=add_le_add (sum_localSoftPenalty_le n (j+1) (finestField n j p.2.2) p.2.1) (ih (p.1,p.2.2))
    exact h.trans_eq (by simp only [historyPenalty,ContinuousMap.coe_mk];ring)

lemma sum_localHistoryBudget_le (n j : ℕ) (p : Field n × History n j) :
    (∑c : Site 4 n,localHistoryBudget n j c p)≤
      localHistoryOverlap*historyAction n j localHistorySoft p := by
  have h1:=sum_localHistoryEnvelope_le n (j+1) (finestField n j p.2)
  have h2:=mul_le_mul_of_nonneg_left (sum_localHistoryPenalty_le n j p)
    (by unfold localHistorySoft localHistoryYoung;positivity : 0≤localHistorySoft)
  simp only [localHistoryBudget,sum_add_distrib,←mul_sum]
  exact (add_le_add h1 h2).trans_eq (by simp only [historyAction,ContinuousMap.coe_mk];ring)


lemma totalAction_le_localBudgets (n j : ℕ) (p : Field n × History n j) :
    localHistoryRadius*SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤
      48*∑c : Site 4 n,localHistoryBudget n j c p := by
  have h:=sum_le_sum (fun q (_ : q∈(univ : Finset (Plaquette 4 n)))=>local_history_plaquette_payment n j p q)
  simp only [←mul_sum] at h
  rw [←SU2WilsonAssembly.ScaleTwo.totalAction_apply] at h
  have he : (∑q : Plaquette 4 n,localHistoryBudget n j q.1 p)=
      6*∑c : Site 4 n,localHistoryBudget n j c p := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,show Fintype.card (Plane 4)=6 by decide,nsmul_eq_mul,Nat.cast_ofNat,mul_sum]
  rw [he] at h
  nlinarith only [h]

lemma historyAction_comparison_coefficient {α : ℝ} (n j : ℕ) (p : Field n × History n j) :
    α*historyAction n j localHistorySoft p≤(α+localHistorySoft)*historyAction n j α p := by
  have hS:=SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (scaleIndex n (j+1)) (finestField n j p.2)
  have hP:=historyPenalty_nonneg n j p
  have hsoft : 0≤localHistorySoft:=by norm_num [localHistorySoft,localHistoryYoung]
  change α*(SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2)+
    localHistorySoft*historyPenalty n j p)≤(α+localHistorySoft)*
    (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2)+α*historyPenalty n j p)
  nlinarith only [mul_nonneg hsoft hS,mul_nonneg (sq_nonneg α) hP]

/-- An explicit comparison coefficient chosen before volume, depth and all fields. -/
def localHistoryCoercivity (α : ℝ) : ℝ:=
  α*localHistoryRadius/(48*localHistoryOverlap*(α+localHistorySoft))

lemma localHistoryCoercivity_pos {α : ℝ} (hα : 0<α) : 0<localHistoryCoercivity α := by
  have hδ : 0<localHistoryRadius:=by norm_num [localHistoryRadius]
  have hC:=localHistoryOverlap_pos
  have hsoft : 0<localHistorySoft:=by norm_num [localHistorySoft,localHistoryYoung]
  unfold localHistoryCoercivity
  positivity

/-- Actual classical stochastic histories retain the full extensive coarse Wilson action. -/
theorem historyAction_extensive_lower {α : ℝ} (hα : 0<α) (n j : ℕ) (p : Field n × History n j) :
    localHistoryCoercivity α*SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤historyAction n j α p := by
  have h1:=totalAction_le_localBudgets n j p
  have h2:=mul_le_mul_of_nonneg_left (sum_localHistoryBudget_le n j p) (by norm_num : (0:ℝ)≤48)
  have hclass : localHistoryRadius*SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤
      48*localHistoryOverlap*historyAction n j localHistorySoft p:=by nlinarith only [h1,h2]
  have h3:=mul_le_mul_of_nonneg_left hclass hα.le
  have hC:=localHistoryOverlap_pos
  have h4:=mul_le_mul_of_nonneg_left (historyAction_comparison_coefficient (α:=α) n j p)
    (mul_nonneg (by norm_num : (0:ℝ)≤48) hC.le)
  have hsoft : 0<localHistorySoft:=by norm_num [localHistorySoft,localHistoryYoung]
  have hden : 0<48*localHistoryOverlap*(α+localHistorySoft):=by positivity
  unfold localHistoryCoercivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  nlinarith only [h3,h4]

theorem minimumAction_extensive_lower {α : ℝ} (hα : 0<α) (n j : ℕ) (V : Field n) :
    localHistoryCoercivity α*SU2WilsonAssembly.ScaleTwo.totalAction n V≤minimumAction n j α V :=
  historyAction_extensive_lower hα n j (V,minimizer n j α V)

theorem absoluteCost_extensive_lower {α β : ℝ} (hα : 0<α) (hβ : 0<β) (n j : ℕ) (V : Field n) :
    localHistoryCoercivity α*SU2WilsonAssembly.ScaleTwo.totalAction n V≤absoluteCost n j β α V/β :=
  (minimumAction_extensive_lower hα n j V).trans (absoluteCost_ge n j hβ hα.le V)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedStability
