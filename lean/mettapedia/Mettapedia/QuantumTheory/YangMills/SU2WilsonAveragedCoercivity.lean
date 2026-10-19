import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCurvature
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
/-!
# Nonlinear coercivity of finite averaged Wilson histories

Every history is integrated by the existing normalized SU(2) kernel and
retains its finest Wilson action and all intermediate soft mismatches. An
unconditional one-step curvature bound gives a discrete Riccati majorant.
For J = j+1 kernels, alpha > 0 and retained action at least theta > 0,

  H >= [alpha/(alpha+64)] * min(theta/4, 2^(-34)) / J^3.

The positive coefficient precedes volume, depth, fields and histories.
In particular exponentially cheap histories with fixed positive retained
action are impossible, including histories with vanishing quaternion means.
The attained classical minimum inherits the same bound. For the actual
generated free-energy ratio, a coupling threshold is obtained before the
retained field, but after volume and depth. The polynomial depth loss and
the volume dependence of that threshold are explicit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical Quaternion
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCoercivity
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open SU2WilsonAveragedBlock SU2WilsonAveragedClassical SU2WilsonAveragedLaplace SU2WilsonBlockIntegration

def stepMajorant (r : ℝ) : ℝ := r+65536*r^2

def amplification : ℕ → ℝ → ℝ
  | 0,r => r
  | n+1,r => stepMajorant (amplification n r)

lemma stepMajorant_nonneg {r : ℝ} (hr : 0≤r) : 0≤stepMajorant r := by unfold stepMajorant;positivity

lemma stepMajorant_mono {r s : ℝ} (hr : 0≤r) (hrs : r≤s) :
    stepMajorant r≤stepMajorant s := by unfold stepMajorant;nlinarith

lemma stepMajorant_source {r a : ℝ} (hr : 0≤r) (ha : 0≤a) :
    stepMajorant r+a≤stepMajorant (r+a) := by unfold stepMajorant;nlinarith

lemma amplification_nonneg {r : ℝ} (hr : 0≤r) : ∀ n,0≤amplification n r := by
  intro n
  induction n with
  | zero => exact hr
  | succ n ih => exact stepMajorant_nonneg ih

lemma amplification_mono {r s : ℝ} (hr : 0≤r) (hrs : r≤s) :
    ∀ n,amplification n r≤amplification n s := by
  intro n
  induction n with
  | zero => exact hrs
  | succ n ih => exact stepMajorant_mono (amplification_nonneg hr n) ih

lemma amplification_shift (n : ℕ) (r : ℝ) :
    amplification n (stepMajorant r)=amplification (n+1) r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [amplification,ih]

lemma stepMajorant_div_le {r a b : ℝ} (hr : 0≤r) (ha : 0<a) (hb : 0<b)
    (hab : a=b+65536*r) : stepMajorant (r/a)≤r/b := by
  have hba : b≤a := by linarith
  have hd := div_le_div_of_nonneg_left (by positivity : 0≤65536*r) hb hba
  calc
    _ = (r/a)*(1+65536*r/a) := by unfold stepMajorant;ring
    _ ≤ (r/a)*(1+65536*r/b) := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hr ha.le)
    _ = r/b := by field_simp;rw [hab];ring

lemma amplification_le_fraction {r : ℝ} (hr : 0≤r) :
    ∀ n : ℕ,65536*(n:ℝ)*r<1 → amplification n r≤r/(1-65536*(n:ℝ)*r) := by
  intro n
  induction n with
  | zero => intro _;simp [amplification]
  | succ n ih =>
    intro h
    have hn : 65536*(n:ℝ)*r<1 := by push_cast at h; nlinarith
    have ha : 0<1-65536*(n:ℝ)*r := by linarith
    have hb : 0<1-65536*((n+1:ℕ):ℝ)*r := by linarith
    calc
      _ ≤ stepMajorant (r/(1-65536*(n:ℝ)*r)) := stepMajorant_mono (amplification_nonneg hr n) (ih hn)
      _ ≤ _ := stepMajorant_div_le hr ha hb (by push_cast;ring)

lemma amplification_le_double {r : ℝ} (hr : 0≤r) (n : ℕ)
    (hn : 65536*(n:ℝ)*r≤(1/2:ℝ)) : amplification n r≤2*r := by
  have hf := amplification_le_fraction hr n (by linarith)
  have hd : (1/2:ℝ)≤1-65536*(n:ℝ)*r := by linarith
  have h := div_le_div_of_nonneg_left hr (by norm_num : (0:ℝ)<1/2) hd
  norm_num only [div_div,div_one,one_div] at h
  nlinarith

lemma root_action_step {n : ℕ} (V : Field n) (U : Field (doubleIndex n)) :
    Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction n V)≤
      stepMajorant (Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U))+
        8*Real.sqrt (softPenalty V U) := by
  have hS := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg (doubleIndex n) U
  have h := SU2WilsonAveragedCurvature.action_comparison U hS (SU2WilsonAssembly.ScaleTwo.plaquette_potential_le_totalAction _ U) V
  have he : (1+65536*Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U))*
      Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)=
      stepMajorant (Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U)) := by
    unfold stepMajorant
    ring
  rw [he] at h
  exact h


/-- The penalties are the actual mismatches at every step, finest first. -/
def penaltyAt (n : ℕ) : (j : ℕ) → (Field n × History n j) → Fin (j+1) → ℝ
  | 0,p => fun _ => softPenalty p.1 p.2
  | j+1,p => Fin.cons (softPenalty (finestField n j p.2.2) p.2.1)
      (penaltyAt n j (p.1,p.2.2))

lemma penaltyAt_nonneg (n : ℕ) : ∀ j (p : Field n × History n j) (i : Fin (j+1)),
    0≤penaltyAt n j p i := by
  intro j
  induction j with
  | zero => intro p i;exact softPenalty_nonneg _ _
  | succ j ih =>
    intro p i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact softPenalty_nonneg _ _
    · exact ih _ i

lemma sum_penaltyAt (n : ℕ) : ∀ j (p : Field n × History n j),
    ∑i,penaltyAt n j p i=historyPenalty n j p := by
  intro j
  induction j with
  | zero => intro p;simp [penaltyAt,historyPenalty]
  | succ j ih =>
    intro p
    rw [penaltyAt,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,ih,historyPenalty,ContinuousMap.coe_mk]

def penaltyRoots (n j : ℕ) (p : Field n × History n j) : ℝ :=
  ∑i,Real.sqrt (penaltyAt n j p i)

lemma penaltyRoots_nonneg (n j : ℕ) (p : Field n × History n j) :
    0≤penaltyRoots n j p := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)

lemma penaltyRoots_zero (n : ℕ) (p : Field n × History n 0) :
    penaltyRoots n 0 p=Real.sqrt (softPenalty p.1 p.2) := by
  simp [penaltyRoots,penaltyAt]

lemma penaltyRoots_succ (n j : ℕ) (p : Field n × History n (j+1)) :
    penaltyRoots n (j+1) p=Real.sqrt (softPenalty (finestField n j p.2.2) p.2.1)+
      penaltyRoots n j (p.1,p.2.2) := by
  simp only [penaltyRoots,penaltyAt]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

lemma penaltyRoots_sq_le (n j : ℕ) (p : Field n × History n j) :
    (penaltyRoots n j p)^2≤((j+1:ℕ):ℝ)*historyPenalty n j p := by
  have h := sq_sum_le_card_mul_sum_sq (s:=univ)
    (f:=fun i : Fin (j+1) => Real.sqrt (penaltyAt n j p i))
  simp only [card_univ,Fintype.card_fin,Real.sq_sqrt (penaltyAt_nonneg n j p _),
    sum_penaltyAt] at h
  exact h

/-- The finest Wilson energy and the square roots of all soft mismatches. -/
def rootBudget (n j : ℕ) (p : Field n × History n j) : ℝ :=
  Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2))+
    8*penaltyRoots n j p

lemma rootBudget_nonneg (n j : ℕ) (p : Field n × History n j) :
    0≤rootBudget n j p := add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (penaltyRoots_nonneg n j p))

lemma weighted_sources_sq_le {a b P N α : ℝ} (hα : 0<α) (hN : 0<N)
    (hb : b^2≤N*P) :
    (a+8*b)^2≤(1+64*N/α)*(a^2+α*P) := by
  have hmul := mul_nonneg (by positivity : 0≤α^2+64*α*N) (sub_nonneg.mpr hb)
  have haux : α*N*(a+8*b)^2≤N*(α+64*N)*(a^2+α*P) := by
    nlinarith only [hmul,sq_nonneg (8*N*a-α*b)]
  have he : N*(α+64*N)*(a^2+α*P)=α*N*((1+64*N/α)*(a^2+α*P)) := by
    field_simp
  rw [he] at haux
  exact (mul_le_mul_iff_right₀ (mul_pos hα hN)).mp haux

def historyLoss (α : ℝ) (j : ℕ) : ℝ := 1+64*((j+1:ℕ):ℝ)/α

lemma historyLoss_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<historyLoss α j := by
  unfold historyLoss
  positivity

lemma rootBudget_sq_le (n j : ℕ) {α : ℝ} (hα : 0<α) (p : Field n × History n j) :
    (rootBudget n j p)^2≤historyLoss α j*historyAction n j α p := by
  have h := weighted_sources_sq_le
    (a:=Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2)))
    hα (by positivity : (0:ℝ)<((j+1:ℕ):ℝ)) (penaltyRoots_sq_le n j p)
  rw [Real.sq_sqrt (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _)] at h
  exact h

theorem root_action_history_le (n : ℕ) : ∀ j (p : Field n × History n j),
    Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction n p.1)≤
      amplification (j+1) (rootBudget n j p) := by
  intro j
  induction j with
  | zero =>
    intro p
    have hs := root_action_step p.1 p.2
    have hsrc := stepMajorant_source
      (Real.sqrt_nonneg (SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) p.2))
      (by positivity : 0≤8*Real.sqrt (softPenalty p.1 p.2))
    simpa only [rootBudget,penaltyRoots_zero,finestField,scaleIndex,amplification] using hs.trans hsrc
  | succ j ih =>
    intro p
    have hi := ih (p.1,p.2.2)
    have hs := root_action_step (finestField n j p.2.2) p.2.1
    have hsrc := stepMajorant_source
      (Real.sqrt_nonneg (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) p.2.1))
      (mul_nonneg (by norm_num : (0:ℝ)≤8) (add_nonneg
        (Real.sqrt_nonneg (softPenalty (finestField n j p.2.2) p.2.1))
        (penaltyRoots_nonneg n j (p.1,p.2.2))))
    have hinner : rootBudget n j (p.1,p.2.2)≤stepMajorant (rootBudget n (j+1) p) := by
      change Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2.2))+
        8*penaltyRoots n j (p.1,p.2.2)≤stepMajorant
        (Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) p.2.1)+8*penaltyRoots n (j+1) p)
      rw [penaltyRoots_succ]
      change Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+1)) (finestField n j p.2.2))≤
        stepMajorant (Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) p.2.1))+
          8*Real.sqrt (softPenalty (finestField n j p.2.2) p.2.1) at hs
      calc
        _ ≤ stepMajorant (Real.sqrt (SU2WilsonAssembly.ScaleTwo.totalAction (scaleIndex n (j+2)) p.2.1))+
          8*(Real.sqrt (softPenalty (finestField n j p.2.2) p.2.1)+penaltyRoots n j (p.1,p.2.2)) := by
            nlinarith only [hs]
        _ ≤ _ := hsrc
    exact hi.trans ((amplification_mono (rootBudget_nonneg n j _) hinner (j+1)).trans_eq
      (amplification_shift (j+1) (rootBudget n (j+1) p)))



def historyRadius (α : ℝ) (j : ℕ) : ℝ :=
  1/((131072:ℝ)^2*((j+1:ℕ):ℝ)^2*historyLoss α j)

lemma historyRadius_pos {α : ℝ} (hα : 0<α) (j : ℕ) : 0<historyRadius α j := by
  unfold historyRadius
  exact one_div_pos.mpr (mul_pos (by positivity) (historyLoss_pos hα j))

lemma amplification_small_energy {N : ℕ} (hN : 0<N) {S H u L : ℝ}
    (hS : 0≤S) (hu : 0≤u) (hL : 0<L) (hbudget : u^2≤L*H)
    (hroot : Real.sqrt S≤amplification N u)
    (hH : H≤1/((131072:ℝ)^2*(N:ℝ)^2*L)) : S≤4*L*H := by
  have hn : (0:ℝ)<(N:ℝ) := Nat.cast_pos.mpr hN
  have ht : 0<1/(131072*(N:ℝ)) := by positivity
  have he : L*(1/((131072:ℝ)^2*(N:ℝ)^2*L))=(1/(131072*(N:ℝ)))^2 := by
    field_simp
  have hs := hbudget.trans (mul_le_mul_of_nonneg_left hH hL.le)
  rw [he] at hs
  have hub : u≤1/(131072*(N:ℝ)) := (sq_le_sq₀ hu ht.le).mp hs
  have hnsmall : 65536*(N:ℝ)*u≤(1/2:ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hub (by positivity : 0≤65536*(N:ℝ))
    have heq : 65536*(N:ℝ)*(1/(131072*(N:ℝ)))=(1/2:ℝ) := by field_simp;ring
    rwa [heq] at hm
  have hlin := hroot.trans (amplification_le_double hu N hnsmall)
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg S) (by positivity : 0≤2*u)).mpr hlin
  rw [Real.sq_sqrt hS] at hsq
  nlinarith only [hsq,hbudget]

/-- Small total history cost gives a linear comparison with an explicit
radius. The radius shrinks polynomially with the number of kernels. -/
theorem action_le_of_historyAction_small {α : ℝ} (hα : 0<α) (n j : ℕ)
    (p : Field n × History n j) (hH : historyAction n j α p≤historyRadius α j) :
    SU2WilsonAssembly.ScaleTwo.totalAction n p.1≤4*historyLoss α j*historyAction n j α p := by
  exact amplification_small_energy (Nat.succ_pos j)
    (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n p.1) (rootBudget_nonneg n j p)
    (historyLoss_pos hα j) (rootBudget_sq_le n j hα p) (root_action_history_le n j p) hH

/-- This applies to every nonlinear soft history, including zero path means. -/
theorem historyAction_lower {α : ℝ} (hα : 0<α) (n j : ℕ) (p : Field n × History n j) :
    min (SU2WilsonAssembly.ScaleTwo.totalAction n p.1/(4*historyLoss α j)) (historyRadius α j)≤
      historyAction n j α p := by
  by_cases hH : historyAction n j α p≤historyRadius α j
  · have h := action_le_of_historyAction_small hα n j p hH
    exact (min_le_left _ _).trans ((div_le_iff₀ (mul_pos (by norm_num) (historyLoss_pos hα j))).mpr (by nlinarith only [h]))
  · exact (min_le_right _ _).trans (le_of_lt (lt_of_not_ge hH))

lemma historyLoss_prefactor {α : ℝ} (hα : 0<α) (j : ℕ) :
    α/(α+64)*historyLoss α j≤((j+1:ℕ):ℝ) := by
  have he : α/(α+64)*historyLoss α j=(α+64*((j+1:ℕ):ℝ))/(α+64) := by
    unfold historyLoss
    field_simp
  rw [he]
  apply (div_le_iff₀ (by positivity : 0<α+64)).mpr
  have hj : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  nlinarith only [hj,mul_nonneg hα.le (sub_nonneg.mpr hj)]

/-- A scalar comparison keeps the depth exponent explicit. -/
lemma cubic_lower_comparison {p L N c S A : ℝ} (hN : 1≤N) (hL : 0<L)
    (hc : 0≤c) (hA : 0<A) (hpL : p*L≤N)
    (hcS : 4*c≤S) (hcA : A*c≤1) :
    p*c/N^3≤min (S/(4*L)) (1/(A*N^2*L)) := by
  have hn : 0<N := by linarith
  have hn3 : 0<N^3 := pow_pos hn _
  have hN3 : N≤N^3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (by positivity : 0≤N*(N+1))]
  have hSn : 0≤S := (by positivity : 0≤4*c).trans hcS
  apply le_min
  · apply (div_le_div_iff₀ hn3 (by positivity : 0<4*L)).mpr
    have h1 := mul_le_mul_of_nonneg_right hpL (by positivity : 0≤4*c)
    have h2 := mul_le_mul_of_nonneg_left hcS hn.le
    have h3 := mul_le_mul_of_nonneg_right hN3 hSn
    nlinarith only [h1,h2,h3]
  · apply (div_le_div_iff₀ hn3 (by positivity : 0<A*N^2*L)).mpr
    have h1 := mul_le_mul_of_nonneg_right hpL (by positivity : 0≤A*N^2*c)
    have h2 := mul_le_mul_of_nonneg_left hcA hn3.le
    nlinarith only [h1,h2]

/-- The coefficient is positive for positive alpha and retained action. -/
def coercivityConstant (α θ : ℝ) : ℝ :=
  α/(α+64)*min (θ/4) (1/(131072:ℝ)^2)

lemma coercivityConstant_pos {α θ : ℝ} (hα : 0<α) (hθ : 0<θ) :
    0<coercivityConstant α θ := by
  unfold coercivityConstant
  exact mul_pos (div_pos hα (by positivity)) (lt_min (by positivity) (by positivity))

/-- A positive, volume-independent coefficient controls every actual soft
history with a retained plaquette action bounded below. Its depth loss is
cubic; this does not assert a depth-independent stability barrier. -/
theorem historyAction_polynomial_lower {α θ : ℝ} (hα : 0<α) (hθ : 0<θ)
    (n j : ℕ) (p : Field n × History n j)
    (hV : θ≤SU2WilsonAssembly.ScaleTwo.totalAction n p.1) :
    coercivityConstant α θ/((j+1:ℕ):ℝ)^3≤historyAction n j α p := by
  have hj : (1:ℝ)≤((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  have hc0 : 0≤min (θ/4) (1/(131072:ℝ)^2) := le_min (by positivity) (by positivity)
  have hcS : 4*min (θ/4) (1/(131072:ℝ)^2)≤SU2WilsonAssembly.ScaleTwo.totalAction n p.1 := by
    have h := min_le_left (θ/4) (1/(131072:ℝ)^2)
    linarith
  have hcA : (131072:ℝ)^2*min (θ/4) (1/(131072:ℝ)^2)≤1 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (θ/4) (1/(131072:ℝ)^2))
      (by positivity : 0≤(131072:ℝ)^2)
    norm_num at h ⊢
    exact h
  exact (cubic_lower_comparison hj (historyLoss_pos hα j)
    hc0 (by positivity : 0<(131072:ℝ)^2) (historyLoss_prefactor hα j) hcS hcA).trans
      (historyAction_lower hα n j p)

/-- Taking the actual attained minimum does not change the bound. -/
theorem minimumAction_polynomial_lower {α θ : ℝ} (hα : 0<α) (hθ : 0<θ)
    (n j : ℕ) (V : Field n) (hV : θ≤SU2WilsonAssembly.ScaleTwo.totalAction n V) :
    coercivityConstant α θ/((j+1:ℕ):ℝ)^3≤SU2WilsonAveragedLimit.minimumAction n j α V :=
  historyAction_polynomial_lower hα hθ n j (V,SU2WilsonAveragedLimit.minimizer n j α V) hV



/-- This finite-temperature bound uses the aligned-kernel baseline, before
subtracting the identity-field free energy. -/
theorem absoluteCost_polynomial_lower {α θ β : ℝ} (hα : 0<α) (hθ : 0<θ) (hβ : 0<β)
    (n j : ℕ) (V : Field n) (hV : θ≤SU2WilsonAssembly.ScaleTwo.totalAction n V) :
    coercivityConstant α θ/((j+1:ℕ):ℝ)^3≤SU2WilsonAveragedLimit.absoluteCost n j β α V/β :=
  (minimumAction_polynomial_lower hα hθ n j V hV).trans
    (SU2WilsonAveragedLimit.absoluteCost_ge n j hβ hα.le V)

lemma generatedFreeEnergy_div_eq (n j : ℕ) (β α : ℝ) (V : Field n) :
    generatedFreeEnergy n j β α V/β=
      SU2WilsonAveragedLimit.absoluteCost n j β α V/β-
        SU2WilsonAveragedLimit.absoluteCost n j β α 1/β := by
  rw [←sub_div]
  unfold generatedFreeEnergy SU2WilsonAveragedLimit.absoluteCost
  rw [Real.log_div (relativeDensity_pos n j β α V).ne' (relativeDensity_pos n j β α 1).ne']
  ring

/-- The retained field is quantified after the threshold. The threshold
still depends on volume and depth; no volume-uniform entropy estimate is
asserted here. The identity reference interaction is subtracted exactly. -/
theorem exists_threshold_generatedFreeEnergy_polynomial_lower {α θ : ℝ}
    (hα : 0<α) (hθ : 0<θ) (n j : ℕ) :
    ∃ B : ℝ, ∀ β : ℝ, B≤β → 0<β ∧ ∀ V : Field n,
      θ≤SU2WilsonAssembly.ScaleTwo.totalAction n V →
      coercivityConstant α θ/(2*((j+1:ℕ):ℝ)^3)≤generatedFreeEnergy n j β α V/β := by
  let δ : ℝ := coercivityConstant α θ/(2*((j+1:ℕ):ℝ)^3)
  have hδ : 0<δ := div_pos (coercivityConstant_pos hα hθ) (by positivity)
  obtain ⟨B,hB⟩ := SU2WilsonAveragedLimit.exists_threshold_absoluteCost_le n j hα.le
    (1 : Field n) (SU2WilsonAveragedLimit.unitHistory n j) hδ
  refine ⟨B,fun β hβ => ?_⟩
  obtain ⟨hb,hu⟩ := hB β hβ
  rw [SU2WilsonAveragedLimit.historyAction_unitHistory,zero_add] at hu
  refine ⟨hb,fun V hV => ?_⟩
  have hl := absoluteCost_polynomial_lower hα hθ hb n j V hV
  rw [generatedFreeEnergy_div_eq]
  dsimp only [δ] at hu
  have he : coercivityConstant α θ/((j+1:ℕ):ℝ)^3=
      2*(coercivityConstant α θ/(2*((j+1:ℕ):ℝ)^3)) := by ring
  rw [he] at hl
  linarith

/-- Exponentially cheap nonlinear histories with a fixed positive retained
action are impossible, even when the spatial volume varies with depth. -/
theorem not_exponentially_cheap {α θ q : ℝ} (hα : 0<α) (hθ : 0<θ)
    (hq : 0<q) (hq1 : q<1) (n : ℕ → ℕ) (V : ∀ j,Field (n j))
    (h : ∀ j,History (n j) j)
    (hV : ∀ j,θ≤SU2WilsonAssembly.ScaleTwo.totalAction (n j) (V j)) :
    ¬∃ R : ℝ,∀ j,historyAction (n j) j α (V j,h j)≤R*q^j := by
  rintro ⟨R,hR⟩
  have hbase := tendsto_pow_const_mul_const_pow_of_lt_one 3 hq.le hq1
  have hs : Filter.Tendsto (fun j : ℕ => ((j+1:ℕ):ℝ)^3*q^j)
      Filter.atTop (nhds (0:ℝ)) := by
    have hh := (hbase.comp (Filter.tendsto_add_atTop_nat 1)).div_const q
    simpa [pow_succ,mul_assoc,div_eq_mul_inv,hq.ne'] using hh
  have hlim := hs.const_mul R
  have hlow : ∀ j,coercivityConstant α θ≤R*(((j+1:ℕ):ℝ)^3*q^j) := by
    intro j
    have hl := historyAction_polynomial_lower hα hθ (n j) j (V j,h j) (hV j)
    have hp : (0:ℝ)<((j+1:ℕ):ℝ)^3 := by positivity
    have hc := (div_le_iff₀ hp).mp hl
    have hu := mul_le_mul_of_nonneg_right (hR j) hp.le
    nlinarith only [hc,hu]
  have hz : coercivityConstant α θ≤0 := by
    have he := ge_of_tendsto hlim (Filter.Eventually.of_forall hlow)
    simpa only [mul_zero] using he
  exact (not_le_of_gt (coercivityConstant_pos hα hθ)) hz

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedCoercivity
