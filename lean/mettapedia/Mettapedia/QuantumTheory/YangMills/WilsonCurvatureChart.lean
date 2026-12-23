import Mettapedia.Analysis.QuadraticExtraction
import Mettapedia.QuantumTheory.YangMills.SU2WilsonJets
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization

/-!
# Curvature in ordered SU(2) rotation charts

Each face is specified by its four positive links in boundary order.
The test chart may rotate shared links repeatedly. Its radius enters
once for each differentiated factor, including inverse links.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureChart

open StrongCouplingCrossing SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonJets
open SU2WilsonAveragedLinearization (quaternion_inv_star)

variable {α ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Imaginary components of the ordered face products. -/
def face (e : ι → Fin 4 → α) (U : α → SU2) (i : ι) : Vector :=
  vector (holonomy (U ∘ e i))

/-- The list records matrix order from left to right. -/
def rotate (U : α → SU2) : List (α → E →L[ℝ] Vector) → E → α → SU2
  | [], _, a => U a
  | L :: ls, x, a => expChart (L a x) * rotate U ls x a

@[simp] theorem rotate_zero (U : α → SU2) (ls : List (α → E →L[ℝ] Vector)) :
    rotate U ls 0 = U := by
  induction ls with
  | nil => rfl
  | cons L ls ih => funext a; simp [rotate,ih]

theorem jet_exp (L : E →L[ℝ] Vector) {r : ℝ} (hl : ‖L‖ ≤ r) :
    JetBoundAt (fun x => quaternion (expChart (L x))) 0 r := by
  let T := imaginaryL.comp L
  have he : (fun x => quaternion (expChart (L x))) = NormedSpace.exp ∘ T := by
    funext x
    exact quaternion_expChart _
  rw [he]
  refine ⟨contDiff_quaternion_exp.comp T.contDiff,fun k => ?_⟩
  have ht : ‖T‖ ≤ r := (imaginaryL.opNorm_comp_le L).trans
    ((mul_le_mul norm_imaginaryL_le hl (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [T.iteratedFDeriv_comp_right contDiff_quaternion_exp 0 (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k (NormedSpace.exp : ℍ → ℍ) (T 0)‖ * ∏ _i : Fin k, ‖T‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ Real.exp ‖T 0‖ * ‖T‖ ^ k := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (norm_iteratedFDeriv_exp_le _ k) (by positivity)
    _ ≤ _ := by simpa using pow_le_pow_left₀ (norm_nonneg T) ht k

theorem jet_rotate (U : α → SU2) (ls : List (α → E →L[ℝ] Vector)) {r : ℝ} (hr : 0 ≤ r)
    (a : α) (hl : ∀ L ∈ ls, ‖L a‖ ≤ r) :
    JetBoundAt (fun x => quaternion (rotate U ls x a)) 0 (ls.length*r) := by
  induction ls with
  | nil => simpa [rotate] using jet_const (0 : E) (U a)
  | cons L ls ih =>
    simp only [List.forall_mem_cons] at hl
    have hh := jet_mul hr (by positivity) (jet_exp (L a) hl.1) (ih hl.2)
    simpa only [rotate,quaternion_mul,List.length_cons,Nat.cast_succ,add_mul,one_mul,
      add_comm r] using hh

theorem jet_holonomy (U : E → α → SU2) (e : Fin 4 → α) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, JetBoundAt (fun x => quaternion (U x (e i))) 0 r) :
    JetBoundAt (fun x => quaternion (holonomy (U x ∘ e))) 0 (4*r) := by
  have hh := jet_mul (by positivity) hr
    (jet_mul (by positivity) hr (jet_mul hr hr (h 0) (h 1)) (jet_star (h 2))) (jet_star (h 3))
  simpa only [holonomy,Function.comp_apply,quaternion_mul,quaternion_inv_star,
    show r+r+r+r = 4*r by ring] using hh

variable [Fintype ι]

theorem face_jet (U : E → α → SU2) (e : ι → Fin 4 → α) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, JetBoundAt (fun x => quaternion (U x (e i j))) 0 r) :
    ContDiff ℝ ω (face e ∘ U) ∧
    ∀ k : ℕ, ‖iteratedFDeriv ℝ k (face e ∘ U) 0‖ ≤ (4*r)^k := by
  have hh (i : ι) := jet_holonomy U (e i) hr (h i)
  have he : ContDiff ℝ ω (face e ∘ U) :=
    contDiff_pi.mpr fun i => vectorCLM.contDiff.comp (hh i).1
  refine ⟨he, fun k => ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_⟩
  intro m
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let P : (ι → Vector) →L[ℝ] Vector := ContinuousLinearMap.proj i
  have hv := vectorCLM.norm_iteratedFDeriv_comp_left (x := 0)
    (hh i).1.contDiffAt (by simp : (k:ℕ∞ω) ≤ ω)
  have hp : ‖iteratedFDeriv ℝ k (P ∘ (face e ∘ U)) 0‖ ≤ (4*r)^k :=
    hv.trans ((mul_le_mul norm_vectorCLM_le ((hh i).2 k) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  rw [P.iteratedFDeriv_comp_left he.contDiffAt (by simp)] at hp
  exact ContinuousMultilinearMap.le_of_opNorm_le hp m

theorem norm_face (U : α → SU2) (e : ι → Fin 4 → α) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ i, ‖quaternion (holonomy (U ∘ e i)) - 1‖ ≤ t) :
    ‖face e U‖ ≤ t := by
  apply (pi_norm_le_iff_of_nonneg ht).mpr
  intro i
  have hh := vectorCLM.le_of_opNorm_le norm_vectorCLM_le
    (quaternion (holonomy (U ∘ e i)) - 1)
  simp only [one_mul,map_sub,vectorCLM_apply,show vectorL (1:ℍ)=0 from vectorL_real 1,
    sub_zero] at hh
  exact hh.trans (hu i)

/-- The chart can be an ordinary weighted exponential chart or a list of
successive left variations. Only the four reads of each tested plaquette
enter the assumptions. -/
theorem scaled_face (U : α → SU2) (e : ι → Fin 4 → α) (ls : List (α → E →L[ℝ] Vector))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : ls.length ≤ 5)
    (hu : ∀ i, ‖quaternion (holonomy (U ∘ e i)) - 1‖ ≤ t)
    (hl : ∀ i j L, L ∈ ls → ‖L (e i j)‖ ≤ 4*t) :
    ContDiff ℝ ω (face e ∘ rotate U ls) ∧
    ∀ k : ℕ, ‖iteratedFDeriv ℝ k (face e ∘ rotate U ls) 0‖ ≤ 80^k*t := by
  obtain ⟨he,h⟩ := face_jet (rotate U ls) e (by positivity : 0 ≤ ls.length*(4*t))
    (fun i j => jet_rotate U ls (by positivity) _ (hl i j))
  refine ⟨he, fun k => ?_⟩
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Function.comp_apply,rotate_zero,pow_zero,one_mul]
    exact norm_face U e ht hu
  | succ k =>
    have hh : (ls.length:ℝ) ≤ 5 := by exact_mod_cast hs
    have hh' : 4*(ls.length*(4*t)) ≤ 80*t := by nlinarith
    refine (h _).trans ((pow_le_pow_left₀ (by positivity) hh' _).trans ?_)
    rw [mul_pow,pow_succ t]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht (pow_le_one₀ ht ht')) (by positivity)

open Mettapedia.Analysis.QuadraticExtraction

/-- Uniform test cost after moving the constant and the curvature tensor
out of an interaction. The chart used to compute B may be different. -/
theorem remove (U : α → SU2) (e : ι → Fin 4 → α) (ls : List (α → E →L[ℝ] Vector))
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hs : ls.length ≤ 5)
    (hu : ∀ i, ‖quaternion (holonomy (U ∘ e i)) - 1‖ ≤ t)
    (hl : ∀ i j L, L ∈ ls → ‖L (e i j)‖ ≤ 4*t)
    {G : (α → SU2) → ℝ} {C : ℝ} (hc : ‖G 1‖ ≤ C)
    (hf : ContDiff ℝ 5 (G ∘ rotate U ls))
    {B : (ι → Vector) →L[ℝ] (ι → Vector) →L[ℝ] ℝ}
    (hb : ‖B‖ ≤ 16*C/t^2) {k : ℕ} (hk : k ≤ 5)
    (hF : ‖iteratedFDeriv ℝ k (G ∘ rotate U ls) 0‖ ≤ C) :
    ‖iteratedFDeriv ℝ k
        ((fun V => G V - G 1 - quadratic B (face e) V) ∘ rotate U ls) 0‖ ≤
      (2+8*160^5)*C := by
  obtain ⟨he,h⟩ := scaled_face U e ls ht.le ht' hs hu hl
  have hh : ContDiff ℝ (5 : ℕ) (G ∘ rotate U ls) := by simpa using hf
  exact (subtraction_bound hk (by norm_num : (1:ℝ) ≤ 2*80) ht hc hb hh
    (he.of_le (by simp)) 0 hF (fun i _ => h i)).trans_eq (by ring)

variable [Fintype α]

def angle (w : α → ℝ) (X : α → Vector) (a : α) : SU2 :=
  expChart (w a • X a)

def letter (w : α → ℝ) (a : α) : (α → Vector) →L[ℝ] Vector :=
  w a • ContinuousLinearMap.proj a

omit [Fintype α] in
@[simp] theorem angle_zero (w : α → ℝ) : angle w 0 = 1 := by
  funext a
  simp [angle]

omit [Fintype α] [Fintype ι] in
@[simp] theorem face_one (e : ι → Fin 4 → α) : face e 1 = 0 := by
  funext i
  simp [face,holonomy]

theorem letter_bound (w : α → ℝ) (a : α) : ‖letter w a‖ ≤ ‖w a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖w a • x a‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x a) (norm_nonneg _)

theorem face_smooth (w : α → ℝ) (e : ι → Fin 4 → α) :
    ContDiff ℝ ω (face e ∘ angle w) :=
  (face_jet (angle w) e (norm_nonneg w) fun i j =>
    jet_exp (letter w (e i j)) ((letter_bound w _).trans (norm_le_pi_norm w _))).1

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

theorem exp_deriv (L : E →L[ℝ] Vector) :
    HasFDerivAt (fun x => quaternion (expChart (L x))) (imaginaryL.comp L) 0 := by
  have he : HasFDerivAt (NormedSpace.exp : ℍ → ℍ) (1 : ℍ →L[ℝ] ℍ)
      ((imaginaryL.comp L) 0) := by
    simpa using hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := ℍ)
  simp only [quaternion_expChart]
  exact he.comp 0 (imaginaryL.comp L).hasFDerivAt

/-- Linearization of ordered multiplication at identity. -/
theorem mul_deriv {f g : E → SU2} {A B : E →L[ℝ] Vector}
    (hf : HasFDerivAt (fun x => quaternion (f x)) (imaginaryL.comp A) 0)
    (hg : HasFDerivAt (fun x => quaternion (g x)) (imaginaryL.comp B) 0)
    (h0 : f 0 = 1) (h1 : g 0 = 1) :
    HasFDerivAt (fun x => quaternion (f x * g x)) (imaginaryL.comp (A+B)) 0 := by
  convert! hf.mul' hg using 1
  · funext x; exact quaternion_mul _ _
  · simp [h0,h1,ContinuousLinearMap.comp_add,add_comm]

theorem inv_deriv {f : E → SU2} {A : E →L[ℝ] Vector}
    (hf : HasFDerivAt (fun x => quaternion (f x)) (imaginaryL.comp A) 0) :
    HasFDerivAt (fun x => quaternion (f x)⁻¹) (imaginaryL.comp (-A)) 0 := by
  convert! hf.star using 1
  · funext x; exact quaternion_inv_star _
  · apply ContinuousLinearMap.ext
    intro x
    change imaginary (-A x) = star (imaginary (A x))
    rw [map_neg]
    apply Quaternion.ext <;> simp

open ContinuousLinearMap in
theorem curl (w : α → ℝ) (e : ι → Fin 4 → α) (X : α → Vector) (i : ι) :
    fderiv ℝ (face e ∘ angle w) 0 X i =
      w (e i 0) • X (e i 0) + w (e i 1) • X (e i 1) -
      w (e i 2) • X (e i 2) - w (e i 3) • X (e i 3) := by
  let V (j : Fin 4) (x : α → Vector) := angle w x (e i j)
  have he (j : Fin 4) :
      HasFDerivAt (fun x => quaternion (V j x)) (imaginaryL.comp (letter w (e i j))) 0 :=
    exp_deriv (letter w (e i j))
  have h0 (j : Fin 4) : V j 0 = 1 := by simp [V]
  have h := mul_deriv (mul_deriv (mul_deriv (he 0) (he 1) (h0 _) (h0 _))
    (inv_deriv (he 2)) (by simp [h0]) (by simp [h0]))
      (inv_deriv (he 3)) (by simp [h0]) (by simp [h0])
  let P : (ι → Vector) →L[ℝ] Vector := ContinuousLinearMap.proj i
  have hh := (P.hasFDerivAt.comp 0
    ((face_smooth w e).differentiable (by simp) 0).hasFDerivAt).unique
      (vectorCLM.hasFDerivAt.comp 0 h)
  have hv := congrArg (fun T : (α → Vector) →L[ℝ] Vector => T X) hh
  simpa only [P,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,vectorCLM_apply,
    imaginaryL_apply,vectorL_imaginary,add_apply,neg_apply,
    sub_eq_add_neg,letter,smul_apply] using hv

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureChart
