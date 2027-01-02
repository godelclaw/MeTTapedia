import Mettapedia.QuantumTheory.YangMills.MaxwellAveragedBackground
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHessian

/-!
# The actual charged Wilson response about constant flat SU(2) backgrounds

The two Lie directions orthogonal to the Cartan axis are represented by one
complex field. Constant commuting links act by their squared complex phases.
The ordered connectors, actual sixteen-path quaternion mean and Wilson
plaquette action are differentiated explicitly. Their quadratic curvature
energy obeys the sharp complete-cell comparison at every finite depth.
The full finite-parameter single-link kernel Hessian retains its positive
radial-normalizer correction explicitly.

These are flat-background tangent statements. They do not assert a nonlinear
small-field neighborhood, an all-background conditional gap, a Haar entropy
comparison or a depth-uniform nonlinear free-energy barrier.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset
open scoped Classical ComplexConjugate Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFlat
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths SU2WilsonCoordinates
open SU2WilsonBlockPilot
open MaxwellAveragedBlock (Cell cellPoint)

private instance : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

def charged : ℂ →ₗ[ℝ] ℍ where
  toFun z := ⟨0,0,z.re,z.im⟩
  map_add' z w := by apply Quaternion.ext <;> simp
  map_smul' r z := by apply Quaternion.ext <;> simp [Complex.real_smul]

def chargedL : ℂ →L[ℝ] ℍ := charged.toContinuousLinearMap

@[simp] lemma chargedL_apply (z : ℂ) : chargedL z=charged z := rfl

@[simp] lemma star_charged (z : ℂ) : star (charged z)= -charged z := by
  apply Quaternion.ext <;> simp [charged]

lemma norm_charged (z : ℂ) : ‖charged z‖=‖z‖ := by
  have h : ‖charged z‖^2=‖z‖^2 := by
    rw [pow_two,←Quaternion.normSq_eq_norm_mul_self,←Complex.normSq_eq_norm_sq]
    simp [charged,Quaternion.normSq_def',Complex.normSq_apply,pow_two]
  nlinarith [norm_nonneg (charged z),norm_nonneg z]

lemma complex_mul_charged (u z : ℂ) : (u:ℍ)*charged z=charged (u*z) := by
  apply Quaternion.ext <;> simp [charged]

lemma charged_mul_complex (z u : ℂ) : charged z*(u:ℍ)=charged (z*conj u) := by
  apply Quaternion.ext <;> simp [charged]

lemma star_complex (u : ℂ) : star (u:ℍ)=((conj u:ℂ):ℍ) := by
  apply Quaternion.ext <;> simp

lemma complex_adjoint_charged (u z : ℂ) :
    (u:ℍ)*charged z*star (u:ℍ)=charged (u^2*z) := by
  rw [complex_mul_charged,star_complex,charged_mul_complex]
  congr 1
  simp only [starRingEnd_self_apply]
  ring

lemma complex_mul_star (u : ℂ) (hu : ‖u‖=1) : (u:ℍ)*star (u:ℍ)=1 := by
  rw [star_complex,←Quaternion.coeComplex_mul,Complex.mul_conj',hu]
  norm_num

lemma complex_charged_commute (u z : ℂ) (hu : ‖u‖=1) :
    (u:ℍ)*charged z=charged (u^2*z)*(u:ℍ) := by
  rw [←complex_adjoint_charged,mul_assoc,Quaternion.star_mul_self]
  have h : Quaternion.normSq (u:ℍ)=1 := by
    have hq := complex_mul_star u hu
    rw [Quaternion.self_mul_star] at hq
    exact Quaternion.coe_injective hq
  rw [h]
  simp

/-- Left-trivialized charged tangents compose by the background adjoint phase. -/
lemma tangent_mul (u v a b : ℂ) (hu : ‖u‖=1) :
    (charged a*(u:ℍ))*(v:ℍ)+(u:ℍ)*(charged b*(v:ℍ)) =
      charged (a+u^2*b)*((u*v:ℂ):ℍ) := by
  rw [map_add,add_mul,Quaternion.coeComplex_mul]
  rw [←mul_assoc,complex_charged_commute u b hu]
  noncomm_ring

/-- The constant Cartan background value of an ordered path. -/
def walkBackground (u : Fin 4 → ℂ) : List (Fin 4) → ℂ
  | [] => 1
  | μ::ds => u μ*walkBackground u ds

lemma norm_walkBackground (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1) (ds : List (Fin 4)) :
    ‖walkBackground u ds‖=1 := by
  induction ds with
  | nil => simp [walkBackground]
  | cons μ ds ih => simp [walkBackground,hu,ih]

def walkSum {n : ℕ} (ζ : Fin 4 → ℂ) (A : Link 4 n → ℂ)
    (x : Site 4 n) : List (Fin 4) → ℂ
  | [] => 0
  | μ::ds => A (x,μ)+ζ μ*walkSum ζ A (x+step μ) ds

lemma quaternion_walk_background {n : ℕ} (u : Fin 4 → ℂ) (U : Link 4 n → SU2)
    (hU : ∀ l, quaternion (U l)=(u l.2:ℍ)) (x : Site 4 n) (ds : List (Fin 4)) :
    quaternion (walk U x ds)=(walkBackground u ds:ℍ) := by
  induction ds generalizing x with
  | nil => simp [walk,walkBackground]
  | cons μ ds ih => simp only [walk,walkBackground,quaternion_mul,hU,ih,Quaternion.coeComplex_mul]

lemma hasDerivAt_walk {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (U : ℝ → Link 4 n → SU2) (A : Link 4 n → ℂ)
    (hU : ∀ l, quaternion (U 0 l)=(u l.2:ℍ))
    (hdU : ∀ l, HasDerivAt (fun t => quaternion (U t l)) (charged (A l)*(u l.2:ℍ)) 0)
    (x : Site 4 n) (ds : List (Fin 4)) :
    HasDerivAt (fun t => quaternion (walk (U t) x ds))
      (charged (walkSum (fun μ => (u μ)^2) A x ds)*(walkBackground u ds:ℍ)) 0 := by
  induction ds generalizing x with
  | nil => simpa [walk,walkSum,walkBackground] using hasDerivAt_const (0:ℝ) (1:ℍ)
  | cons μ ds ih =>
    have h := (hdU (x,μ)).mul (ih (x+step μ))
    convert! h using 1
    · funext t; simp only [walk,quaternion_mul,Pi.mul_apply]
    · simp only [quaternion_walk_background u (U 0) hU,hU,walkSum,walkBackground]
      exact (tangent_mul _ _ _ _ (hu μ)).symm

lemma tangent_star (u a : ℂ) (hu : ‖u‖=1) :
    star (charged a*(u:ℍ))=charged (-(conj u)^2*a)*((conj u:ℂ):ℍ) := by
  rw [star_mul,star_complex,star_charged,mul_neg,
    complex_charged_commute (conj u) a (by simpa using hu)]
  simp only [map_neg,neg_mul]

lemma walkBackground_directions (u : Fin 4 → ℂ) (ε : Cell 4) :
    walkBackground u (directions ε) = ∏ μ, (u μ)^(ε μ).val := by
  rw [Fin.prod_univ_four]
  have hb : ε=![ε 0,ε 1,ε 2,ε 3] := by ext i;fin_cases i <;> rfl
  rw [hb]
  generalize ε 0=a,ε 1=b,ε 2=c,ε 3=d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [directions,walkBackground,mul_assoc]

lemma walkBackground_sq (u : Fin 4 → ℂ) (ε : Cell 4) :
    (walkBackground u (directions ε))^2=MaxwellAveragedBackground.cellPhase (fun μ => (u μ)^2) ε := by
  rw [walkBackground_directions]
  unfold MaxwellAveragedBackground.cellPhase
  rw [←Finset.prod_pow]
  apply prod_congr rfl
  intro μ _
  rw [←pow_mul,←pow_mul]
  congr 1
  omega

def connectorSum {n : ℕ} (u : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ)
    (x : Site 4 n) (ε : Cell 4) : ℂ :=
  walkSum (fun μ => (u μ)^2) A (doubleSite x) (directions ε)

def pathSum {n : ℕ} (u : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ)
    (l : Link 4 n) (ε : Cell 4) : ℂ :=
  connectorSum u A l.1 ε+MaxwellAveragedBackground.cellPhase (fun μ => (u μ)^2) ε*
    (A (cellPoint l.1 ε,l.2)+(u l.2)^2*A (cellPoint l.1 ε+step l.2,l.2))-
    (u l.2)^4*connectorSum u A (l.1+step l.2) ε

lemma path_background {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (U : Link 4 (doubleIndex n) → SU2) (hU : ∀ l, quaternion (U l)=(u l.2:ℍ))
    (l : Link 4 n) (ε : Cell 4) : quaternion (path U l ε)=(((u l.2)^2:ℂ):ℍ) := by
  simp only [path,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
    connector,quaternion_walk_background u U hU,hU,star_complex,←Quaternion.coeComplex_mul]
  have hc : walkBackground u (directions ε)*conj (walkBackground u (directions ε))=1 := by
    rw [Complex.mul_conj',norm_walkBackground u hu];norm_num
  have he : walkBackground u (directions ε)*u l.2*u l.2*conj (walkBackground u (directions ε))=
      (u l.2)^2 := by calc
    _=(u l.2)^2*(walkBackground u (directions ε)*conj (walkBackground u (directions ε))) := by ring
    _=_ := by rw [hc,mul_one]
  exact congrArg (fun z:ℂ => (z:ℍ)) he

lemma hasDerivAt_mul_charged (f g : ℝ → ℍ) (u v a b : ℂ)
    (hu : ‖u‖=1) (hf0 : f 0=(u:ℍ)) (hg0 : g 0=(v:ℍ))
    (hf : HasDerivAt f (charged a*(u:ℍ)) 0)
    (hg : HasDerivAt g (charged b*(v:ℍ)) 0) :
    HasDerivAt (fun t => f t*g t) (charged (a+u^2*b)*((u*v:ℂ):ℍ)) 0 := by
  convert! hf.mul hg using 1
  rw [hf0,hg0,tangent_mul u v a b hu]

lemma hasDerivAt_star_charged (f : ℝ → ℍ) (u a : ℂ) (hu : ‖u‖=1)
    (hf : HasDerivAt f (charged a*(u:ℍ)) 0) :
    HasDerivAt (fun t => star (f t)) (charged (-(conj u)^2*a)*((conj u:ℂ):ℍ)) 0 := by
  convert! hf.star using 1
  exact (tangent_star u a hu).symm

/-- Exact charged tangent of the actual sixteen common-endpoint paths. -/
lemma hasDerivAt_path {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (U : ℝ → Link 4 (doubleIndex n) → SU2) (A : Link 4 (doubleIndex n) → ℂ)
    (hU : ∀ l, quaternion (U 0 l)=(u l.2:ℍ))
    (hdU : ∀ l, HasDerivAt (fun t => quaternion (U t l)) (charged (A l)*(u l.2:ℍ)) 0)
    (l : Link 4 n) (ε : Cell 4) :
    HasDerivAt (fun t => quaternion (path (U t) l ε))
      (charged (pathSum u A l ε)*(((u l.2)^2:ℂ):ℍ)) 0 := by
  let c := walkBackground u (directions ε)
  have hc : ‖c‖=1 := norm_walkBackground u hu _
  have hc1 : c*conj c=1 := by rw [Complex.mul_conj',hc];norm_num
  have hcder (x : Site 4 n) : HasDerivAt (fun t => quaternion (connector (U t) x ε))
      (charged (connectorSum u A x ε)*(c:ℍ)) 0 :=
    hasDerivAt_walk u hu U A hU hdU (doubleSite x) (directions ε)
  have hc0 (x : Site 4 n) : quaternion (connector (U 0) x ε)=(c:ℍ) :=
    quaternion_walk_background u (U 0) hU (doubleSite x) (directions ε)
  have hp0 : c*u l.2*u l.2*conj c=(u l.2)^2 := by
    calc
      _=(u l.2)^2*(c*conj c) := by ring
      _=_ := by rw [hc1,mul_one]
  have hp1 : (c*u l.2*u l.2)^2*(-(conj c)^2*connectorSum u A (l.1+step l.2) ε) =
      -(u l.2)^4*connectorSum u A (l.1+step l.2) ε := by
    calc
      _=(-(u l.2)^4*connectorSum u A (l.1+step l.2) ε)*(c*conj c)^2 := by ring
      _=_ := by rw [hc1];ring
  have hp2 : connectorSum u A l.1 ε+c^2*A (cellPoint l.1 ε,l.2)+
      (c*u l.2)^2*A (cellPoint l.1 ε+step l.2,l.2)+
      (c*u l.2*u l.2)^2*(-(conj c)^2*connectorSum u A (l.1+step l.2) ε) =
      pathSum u A l ε := by
    rw [hp1]
    have hcs : c^2=MaxwellAveragedBackground.cellPhase (fun μ => (u μ)^2) ε := walkBackground_sq u ε
    rw [pathSum,←hcs]
    ring
  have h1 := hasDerivAt_mul_charged _ _ c (u l.2) _ _ hc (hc0 l.1) (hU _)
    (hcder l.1) (hdU (cellPoint l.1 ε,l.2))
  have hb1 : quaternion (connector (U 0) l.1 ε)*quaternion (U 0 (cellPoint l.1 ε,l.2))=
      ((c*u l.2:ℂ):ℍ) := by rw [hc0,hU,Quaternion.coeComplex_mul]
  have h2 := hasDerivAt_mul_charged _ _ (c*u l.2) (u l.2) _ _ (by rw [norm_mul,hc,hu,mul_one])
    hb1 (hU _) h1 (hdU (cellPoint l.1 ε+step l.2,l.2))
  have hb2 : (quaternion (connector (U 0) l.1 ε)*quaternion (U 0 (cellPoint l.1 ε,l.2)))*
      quaternion (U 0 (cellPoint l.1 ε+step l.2,l.2))=((c*u l.2*u l.2:ℂ):ℍ) := by
    rw [hc0,hU,hU,Quaternion.coeComplex_mul,Quaternion.coeComplex_mul]
  have h3 := hasDerivAt_mul_charged _ _ (c*u l.2*u l.2) (conj c) _ _
    (by rw [norm_mul,norm_mul,hc,hu,mul_one,mul_one]) hb2
    (by rw [hc0,star_complex]) h2 (hasDerivAt_star_charged _ c _ hc (hcder (l.1+step l.2)))
  rw [hp0,hp2] at h3
  convert! h3 using 1
  funext t
  simp only [path,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]

def block {n : ℕ} (u : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) : ℂ :=
  (1/16:ℂ)*∑ ε : Cell 4, pathSum u A l ε

def connectorMean {n : ℕ} (u : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ) (x : Site 4 n) : ℂ :=
  (1/16:ℂ)*∑ ε : Cell 4, connectorSum u A x ε

/-- The shared connectors contribute an exact coarse covariant gradient. -/
lemma block_eq_sub_gradient {n : ℕ} (u : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ) :
    block u A=MaxwellAveragedBackground.block (fun μ => (u μ)^2) A-
      MaxwellAveragedBackground.gradient (fun μ => (u μ)^4) (connectorMean u A) := by
  funext l
  simp only [block,pathSum,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    MaxwellAveragedBackground.block,MaxwellAveragedBackground.gradient,connectorMean,Pi.sub_apply]
  ring

lemma block_background {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (U : Link 4 (doubleIndex n) → SU2) (hU : ∀ l, quaternion (U l)=(u l.2:ℍ)) (l : Link 4 n) :
    mean U l=(((u l.2)^2:ℂ):ℍ) := by
  simp only [mean,path_background u hu U hU]
  norm_num [Cell]
  rw [←smul_mul_assoc]
  have hc : (1/16:ℝ) • (16:ℍ)=1 := by
    change (1/16:ℝ) • ((16:ℝ):ℍ)=1
    rw [Quaternion.smul_coe]
    norm_num
  rw [hc,one_mul]

/-- The charged derivative is computed for the actual nonlinear path mean. -/
theorem hasDerivAt_mean {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (U : ℝ → Link 4 (doubleIndex n) → SU2) (A : Link 4 (doubleIndex n) → ℂ)
    (hU : ∀ l, quaternion (U 0 l)=(u l.2:ℍ))
    (hdU : ∀ l, HasDerivAt (fun t => quaternion (U t l)) (charged (A l)*(u l.2:ℍ)) 0)
    (l : Link 4 n) :
    HasDerivAt (fun t => mean (U t) l) (charged (block u A l)*(((u l.2)^2:ℂ):ℍ)) 0 := by
  have h := (HasDerivAt.fun_sum (u := (univ : Finset (Cell 4)))
    (fun ε _ => hasDerivAt_path u hu U A hU hdU l ε)).const_smul (1/16:ℝ)
  have he : charged (block u A l)*(((u l.2)^2:ℂ):ℍ) =
      (1/16:ℝ) • ∑ ε : Cell 4, charged (pathSum u A l ε)*(((u l.2)^2:ℂ):ℍ) := by
    rw [←sum_mul,←map_sum,←smul_mul_assoc,←map_smul]
    refine congrArg (fun z : ℂ => charged z * (((u l.2)^2:ℂ):ℍ)) ?_
    simp only [block,Complex.real_smul]
    norm_num
  rw [he]
  exact h

/-- The actual connector-anchored charged block retains Maxwell energy at
coefficient one, uniformly over volume and every constant Cartan background. -/
theorem energy_block_le {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) :
    MaxwellAveragedBackground.energy (fun μ => (u μ)^4) (block u A) ≤
      MaxwellAveragedBackground.energy (fun μ => (u μ)^2) A := by
  rw [block_eq_sub_gradient]
  have hp : (fun μ => ((u μ)^2)^2)=(fun μ => (u μ)^4) := by funext μ;ring
  have hg : MaxwellAveragedBackground.gradient (fun μ => (u μ)^4) (-connectorMean u A)=
      -MaxwellAveragedBackground.gradient (fun μ => (u μ)^4) (connectorMean u A) := by
    funext l
    simp only [MaxwellAveragedBackground.gradient,Pi.neg_apply]
    ring
  have h := MaxwellAveragedBackground.energy_block_add_gradient_le (fun μ => (u μ)^2)
    (by intro μ;rw [norm_pow,hu];norm_num) A (-connectorMean u A)
  rw [hp,hg] at h
  simpa only [sub_eq_add_neg] using h

lemma hasDerivAt_loop (f : Fin 4 → ℝ → ℍ) (u v : ℂ) (a b c d : ℂ)
    (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h0 : f 0 0=(u:ℍ)) (h1 : f 1 0=(v:ℍ)) (h2 : f 2 0=(u:ℍ)) (h3 : f 3 0=(v:ℍ))
    (hd0 : HasDerivAt (f 0) (charged a*(u:ℍ)) 0)
    (hd1 : HasDerivAt (f 1) (charged b*(v:ℍ)) 0)
    (hd2 : HasDerivAt (f 2) (charged c*(u:ℍ)) 0)
    (hd3 : HasDerivAt (f 3) (charged d*(v:ℍ)) 0) :
    HasDerivAt (fun t => f 0 t*f 1 t*star (f 2 t)*star (f 3 t))
      (charged (a+u^2*b-v^2*c-d)) 0 := by
  have huu : u*conj u=1 := by rw [Complex.mul_conj',hu];norm_num
  have hvv : v*conj v=1 := by rw [Complex.mul_conj',hv];norm_num
  have hB : u*v*conj u=v := by calc
    _=v*(u*conj u) := by ring
    _=_ := by rw [huu,mul_one]
  have hC : (u*v)^2*(-(conj u)^2*c)= -v^2*c := by calc
    _=(-v^2*c)*(u*conj u)^2 := by ring
    _=_ := by rw [huu];ring
  have hD : v^2*(-(conj v)^2*d)= -d := by calc
    _=(-d)*(v*conj v)^2 := by ring
    _=_ := by rw [hvv];ring
  have hd01 := hasDerivAt_mul_charged _ _ u v a b hu h0 h1 hd0 hd1
  have hd012 := hasDerivAt_mul_charged _ _ (u*v) (conj u) _ _
    (by rw [norm_mul,hu,hv,mul_one]) (by rw [h0,h1,Quaternion.coeComplex_mul])
    (by rw [h2,star_complex]) hd01 (hasDerivAt_star_charged _ u c hu hd2)
  rw [hB,hC] at hd012
  have hb012 : f 0 0*f 1 0*star (f 2 0)=(v:ℍ) := by
    rw [h0,h1,h2,star_complex,←Quaternion.coeComplex_mul,←Quaternion.coeComplex_mul,hB]
  have h := hasDerivAt_mul_charged _ _ v (conj v) _ _ hv hb012
    (by rw [h3,star_complex]) hd012 (hasDerivAt_star_charged _ v d hv hd3)
  rw [hvv,hD] at h
  simpa only [Quaternion.coeComplex_one,mul_one,sub_eq_add_neg,Pi.mul_apply,neg_mul] using h

/-- The charged plaquette tangent is the covariant Maxwell curl. -/
theorem hasDerivAt_holonomy {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (U : ℝ → Link 4 n → SU2) (A : Link 4 n → ℂ)
    (hU : ∀ l, quaternion (U 0 l)=(u l.2:ℍ))
    (hdU : ∀ l, HasDerivAt (fun t => quaternion (U t l)) (charged (A l)*(u l.2:ℍ)) 0)
    (p : Plaquette 4 n) :
    HasDerivAt (fun t => quaternion (holonomy (fun i => U t (linkAt p i))))
      (charged (MaxwellAveragedBackground.curlAt (fun μ => (u μ)^2) A p.1 p.2.1.1 p.2.1.2)) 0 := by
  have h := hasDerivAt_loop (fun i t => quaternion (U t (linkAt p i)))
    (u p.2.1.1) (u p.2.1.2) (A (linkAt p 0)) (A (linkAt p 1)) (A (linkAt p 2)) (A (linkAt p 3))
    (hu _) (hu _) (hU _) (hU _) (hU _) (hU _) (hdU _) (hdU _) (hdU _) (hdU _)
  simp only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  exact h

lemma norm_complex (u : ℂ) : ‖(u:ℍ)‖=‖u‖ := by
  have h : ‖(u:ℍ)‖^2=‖u‖^2 := by
    rw [pow_two,←Quaternion.normSq_eq_norm_mul_self,←Complex.normSq_eq_norm_sq]
    simp [Quaternion.normSq_def',Complex.normSq_apply,pow_two]
  nlinarith [norm_nonneg (u:ℍ),norm_nonneg u]

def cartan (u : ℂ) (hu : ‖u‖=1) : SU2 :=
  ⟨matrix (u:ℍ),matrix_mem (u:ℍ) (by rw [norm_complex,hu])⟩

@[simp] lemma quaternion_cartan (u : ℂ) (hu : ‖u‖=1) : quaternion (cartan u hu)=(u:ℍ) := by
  apply matrix_injective
  rw [matrix_quaternion]
  rfl

def chargedVector (z : ℂ) : Vector := WithLp.toLp 2 ![z.im,z.re,0]

@[simp] lemma imaginary_chargedVector (z : ℂ) : imaginary (chargedVector z)=charged z := by
  apply Quaternion.ext <;> simp [imaginary,chargedVector,charged]

def variation {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 n → ℂ) (t : ℝ) (l : Link 4 n) : SU2 :=
  expChart (t • chargedVector (A l))*cartan (u l.2) (hu l.2)

@[simp] lemma variation_zero {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 n → ℂ) (l : Link 4 n) : quaternion (variation u hu A 0 l)=(u l.2:ℍ) := by
  simp [variation]

lemma hasDerivAt_variation {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 n → ℂ) (l : Link 4 n) :
    HasDerivAt (fun t => quaternion (variation u hu A t l)) (charged (A l)*(u l.2:ℍ)) 0 := by
  have h := (SU2WilsonAveragedHessian.hasDerivAt_expChart (chargedVector (A l))).mul_const (u l.2:ℍ)
  simpa only [variation,quaternion_mul,quaternion_cartan,imaginary_chargedVector] using h

/-- No existence of a chart or tangent curve is assumed: this is the actual
Wilson exponential variation about any constant Cartan field. -/
theorem hasDerivAt_mean_variation {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) :
    HasDerivAt (fun t => mean (variation u hu A t) l)
      (charged (block u A l)*(((u l.2)^2:ℂ):ℍ)) 0 :=
  hasDerivAt_mean u hu (variation u hu A) A (variation_zero u hu A) (hasDerivAt_variation u hu A) l

lemma holonomy_background {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (U : Link 4 n → SU2) (hU : ∀ l, quaternion (U l)=(u l.2:ℍ)) (p : Plaquette 4 n) :
    holonomy (fun i => U (linkAt p i))=1 := by
  apply quaternion_injective
  simp only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,hU,quaternion_one]
  change (u p.2.1.1:ℍ)*(u p.2.1.2:ℍ)*star (u p.2.1.1:ℍ)*star (u p.2.1.2:ℍ)=1
  simp only [star_complex,←Quaternion.coeComplex_mul]
  have he (μ : Fin 4) : u μ*conj (u μ)=1 := by rw [Complex.mul_conj',hu];norm_num
  have h : u p.2.1.1*u p.2.1.2*conj (u p.2.1.1)*conj (u p.2.1.2)=1 := by
    calc
      _=(u p.2.1.1*conj (u p.2.1.1))*(u p.2.1.2*conj (u p.2.1.2)) := by ring
      _=_ := by rw [he,he,mul_one]
  simpa only [Quaternion.coeComplex_one] using congrArg (fun z:ℂ => (z:ℍ)) h

lemma contDiff_variation {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 n → ℂ) (l : Link 4 n) :
    ContDiff ℝ 2 (fun t => quaternion (variation u hu A t l)) := by
  simpa only [variation,quaternion_mul,quaternion_cartan] using
    (SU2WilsonAveragedHessian.contDiff_expChart (chargedVector (A l))).mul
      (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => (u l.2:ℍ)))

lemma contDiff_holonomy {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 n → ℂ) (p : Plaquette 4 n) :
    ContDiff ℝ 2 (fun t => quaternion (holonomy (fun i => variation u hu A t (linkAt p i)))) := by
  have hs (i : Fin 4) : ContDiff ℝ 2
      (fun t => star (quaternion (variation u hu A t (linkAt p i)))) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_variation u hu A _)
  simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using
    (((contDiff_variation u hu A (linkAt p 0)).mul (contDiff_variation u hu A (linkAt p 1))).mul
      (hs 2)).mul (hs 3)

lemma plaquette_hessian {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 n → ℂ) (p : Plaquette 4 n) :
    HasDerivAt (deriv (fun t => SU2WilsonBlockIntegration.potential
      (holonomy (fun i => variation u hu A t (linkAt p i)))))
      (‖MaxwellAveragedBackground.curlAt (fun μ => (u μ)^2) A p.1 p.2.1.1 p.2.1.2‖^2) 0 := by
  have h := SU2WilsonAveragedHessian.potential_hessian
    (fun t => holonomy (fun i => variation u hu A t (linkAt p i)))
    (contDiff_holonomy u hu A p)
    (holonomy_background u hu (variation u hu A 0) (variation_zero u hu A) p)
  rw [(hasDerivAt_holonomy u hu (variation u hu A) A (variation_zero u hu A)
    (hasDerivAt_variation u hu A) p).deriv,norm_charged] at h
  exact h

/-- This is the actual Wilson action Hessian in the two charged Lie directions.
Its quadratic Taylor coefficient is one half of the displayed Maxwell energy. -/
theorem wilson_action_hessian {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 n → ℂ) :
    HasDerivAt (deriv (fun t => SU2WilsonAssembly.ScaleTwo.totalAction n (variation u hu A t)))
      (MaxwellAveragedBackground.energy (fun μ => (u μ)^2) A) 0 := by
  have he : (fun t => SU2WilsonAssembly.ScaleTwo.totalAction n (variation u hu A t))=
      (fun t => ∑ p : Plaquette 4 n, SU2WilsonBlockIntegration.potential
        (holonomy (fun i => variation u hu A t (linkAt p i)))) := by
    funext t
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  rw [he]
  exact SU2WilsonAveragedHessian.hasDerivAt_deriv_sum _ _ (fun p =>
    Filter.Eventually.of_forall (fun t => ((SU2WilsonAveragedHessian.contDiff_potential _
      (contDiff_holonomy u hu A p)).differentiable (by norm_num)).differentiableAt))
    (plaquette_hessian u hu A)

/-- Any finite chain of the actual charged derivatives retains energy. The
unit complex link backgrounds square at every change of scale. -/
theorem energy_history_le (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hu : ∀ i μ, ‖u i μ‖=1) (hscale : ∀ i μ, u i μ=(u (i+1) μ)^2)
    (A : ∀ i, Link 4 (scaleIndex n i) → ℂ) : ∀ j : ℕ,
    (∀ i, i<j → A i=block (u (i+1)) (A (i+1))) →
    MaxwellAveragedBackground.energy (fun μ => (u 0 μ)^2) (A 0) ≤
      MaxwellAveragedBackground.energy (fun μ => (u j μ)^2) (A j) := by
  intro j
  induction j with
  | zero => intro _;exact le_rfl
  | succ j ih =>
    intro hA
    have he := energy_block_le (u (j+1)) (hu (j+1)) (A (j+1))
    have hp : (fun μ => (u (j+1) μ)^4)=(fun μ => (u j μ)^2) := by
      funext μ
      rw [hscale j μ]
      ring
    rw [hp,←hA j (Nat.lt_succ_self j)] at he
    exact (ih (fun i hi => hA i (Nat.lt_succ_of_lt hi))).trans he

/-! ## The normalized kernel in the same flat background -/

open SU2WilsonAveragedHessian (PathIndex meanCurve squareMean)
open SU2WilsonAveragedKernel

lemma unit_square (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1) (μ : Fin 4) : ‖(u μ)^2‖=1 := by
  rw [norm_pow,hu];norm_num

def centeredPath {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) (ε : Cell 4) (t : ℝ) : ℍ :=
  quaternion (path (variation u hu A t) l ε*(cartan ((u l.2)^2) (unit_square u hu l.2))⁻¹)

lemma centeredPath_zero {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) (ε : Cell 4) :
    centeredPath u hu A l ε 0=1 := by
  rw [centeredPath,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
    path_background u hu _ (variation_zero u hu A),quaternion_cartan]
  exact complex_mul_star _ (unit_square u hu l.2)

lemma contDiff_centeredPath {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) (ε : Cell 4) :
    ContDiff ℝ 2 (centeredPath u hu A l ε) := by
  change ContDiff ℝ 2 (fun t => quaternion (path (variation u hu A t) l ε*
    (cartan ((u l.2)^2) (unit_square u hu l.2))⁻¹))
  simpa only [centeredPath,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,quaternion_cartan] using
    (SU2WilsonAveragedHessian.contDiff_path (variation u hu A) (contDiff_variation u hu A) l ε).mul
      (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ => star (((u l.2)^2:ℂ):ℍ)))

lemma deriv_centeredPath {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) (ε : Cell 4) :
    deriv (centeredPath u hu A l ε) 0=charged (pathSum u A l ε) := by
  have h := (hasDerivAt_path u hu (variation u hu A) A (variation_zero u hu A)
    (hasDerivAt_variation u hu A) l ε).mul_const
      (star (((u l.2)^2:ℂ):ℍ))
  simp only [mul_assoc,
    complex_mul_star _ (unit_square u hu l.2),mul_one] at h
  have he : centeredPath u hu A l ε =
      fun t => quaternion (path (variation u hu A t) l ε) * star (((u l.2)^2:ℂ):ℍ) := by
    funext t
    simp only [centeredPath,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star,
      quaternion_cartan]
  rw [he]
  exact h.deriv

lemma centered_mean_eq {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) (t : ℝ) :
    meanCurve (centeredPath u hu A l) t=
      frame 1 (cartan ((u l.2)^2) (unit_square u hu l.2)) (mean (variation u hu A t) l) := by
  simp only [meanCurve,centeredPath,quaternion_mul,frame_apply,quaternion_one,one_mul,mean,
    Finset.sum_mul,smul_mul_assoc,quaternion_inv]

lemma deriv_centered_mean {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) :
    deriv (meanCurve (centeredPath u hu A l)) 0=charged (block u A l) := by
  rw [SU2WilsonAveragedHessian.deriv_meanCurve _ (fun ε => (contDiff_centeredPath u hu A l ε).differentiable (by norm_num))]
  simp only [deriv_centeredPath,←map_sum,←map_smul]
  congr 1
  simp only [block,Complex.real_smul]
  norm_num

def chargedPathVariance {n : ℕ} (u : Fin 4 → ℂ) (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) : ℝ :=
  (1/16:ℝ)*∑ ε : Cell 4, ‖pathSum u A l ε‖^2-‖block u A l‖^2

/-- The full finite-s normalized path-kernel Hessian about any constant
Cartan background. The radial Haar normalizer remains explicit. -/
theorem actual_kernel_hessian {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (B : Link 4 n → ℂ) (s : ℝ) (l : Link 4 n) :
    HasDerivAt (deriv (fun t => -Real.log (rho s (mean (variation u hu A t) l)
      (variation (fun μ => (u μ)^2) (unit_square u hu) B t l))))
      (s*‖B l-block u A l‖^2+s*(1-SU2WilsonAveragedHessian.radialMean s 1)*chargedPathVariance u A l) 0 := by
  let v : ℝ → SU2 := fun t => expChart (t • chargedVector (B l))
  have h := SU2WilsonAveragedHessian.mean_kernel_hessian (centeredPath u hu A l)
    (contDiff_centeredPath u hu A l) (fun ε t => norm_quaternion _)
    (centeredPath_zero u hu A l) v (SU2WilsonAveragedHessian.contDiff_expChart _)
    (by simp [v]) s
  have hvar : squareMean (fun ε => deriv (centeredPath u hu A l ε) 0)-
      ‖deriv (meanCurve (centeredPath u hu A l)) 0‖^2=chargedPathVariance u A l := by
    simp only [squareMean,deriv_centeredPath,deriv_centered_mean,norm_charged,chargedPathVariance]
  rw [hvar,deriv_centered_mean] at h
  have hv : deriv (fun t => quaternion (v t)) 0=charged (B l) := by
    simpa only [v,imaginary_chargedVector] using
      (SU2WilsonAveragedHessian.hasDerivAt_expChart (chargedVector (B l))).deriv
  rw [hv,←map_sub,norm_charged] at h
  have he (t : ℝ) : rho s (meanCurve (centeredPath u hu A l) t) (v t)=
      rho s (mean (variation u hu A t) l)
        (variation (fun μ => (u μ)^2) (unit_square u hu) B t l) := by
    rw [centered_mean_eq]
    have hframe := rho_frame s 1 (cartan ((u l.2)^2) (unit_square u hu l.2))
      (variation (fun μ => (u μ)^2) (unit_square u hu) B t l) (mean (variation u hu A t) l)
    simpa only [one_mul,variation,v,mul_inv_cancel_right] using hframe
  simp_rw [he] at h
  exact h


lemma chargedPathVariance_nonneg {n : ℕ} (u : Fin 4 → ℂ)
    (A : Link 4 (doubleIndex n) → ℂ) (l : Link 4 n) : 0≤chargedPathVariance u A l := by
  have h := MaxwellAveragedBackground.norm_sum_sq_le_card (fun ε : Cell 4 => pathSum u A l ε)
  norm_num only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [chargedPathVariance,block,norm_mul,mul_pow]
  norm_num
  nlinarith

/-- The additional finite-s correction is a bounded positive path variance.
This identifies the leading Gaussian kernel without discarding its normalizer. -/
theorem actual_kernel_hessian_error {n : ℕ} (u : Fin 4 → ℂ) (hu : ∀ μ, ‖u μ‖=1)
    (A : Link 4 (doubleIndex n) → ℂ) (B : Link 4 n → ℂ) {s : ℝ} (hs : 0≤s) (l : Link 4 n) :
    0≤deriv (deriv (fun t => -Real.log (rho s (mean (variation u hu A t) l)
      (variation (fun μ => (u μ)^2) (unit_square u hu) B t l)))) 0-s*‖B l-block u A l‖^2 ∧
    deriv (deriv (fun t => -Real.log (rho s (mean (variation u hu A t) l)
      (variation (fun μ => (u μ)^2) (unit_square u hu) B t l)))) 0-s*‖B l-block u A l‖^2 ≤
        8*chargedPathVariance u A l := by
  rw [(actual_kernel_hessian u hu A B s l).deriv]
  have hn := chargedPathVariance_nonneg u A l
  have hlo := mul_nonneg hs (sub_nonneg.mpr (SU2WilsonAveragedHessian.radialMean_le_one s 1))
  have hhi := SU2WilsonAveragedHessian.normalizer_coefficient_le hs
  constructor
  · nlinarith [mul_nonneg hlo hn]
  · nlinarith [mul_le_mul_of_nonneg_right hhi hn]


end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFlat
