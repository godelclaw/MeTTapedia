import Mettapedia.QuantumTheory.YangMills.WilsonBlockGauge
import Mettapedia.QuantumTheory.YangMills.SU2WilsonCoordinates
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAssembly
import Mathlib.Algebra.Order.Chebyshev
/-!
# Ordered lattice Bianchi identity and nonlinear curvature compatibility

Six actual plaquette holonomies are transported to the same cube vertex in
an explicit order. Their group product is exactly one. The sum of their
imaginary quaternion parts consequently has a quadratic curvature error,
bounded by six times the sum of the six original Wilson potentials.

If every fine plaquette potential is at most epsilon, the squared errors
summed over all cubes of any fixed ordered orientation are at most
1296 * epsilon * S(U). The constant precedes volume, orientation and field.
The exact identity `norm(skew q)^2=V(q)*(2-V(q))` compares this actual
three-color energy with the Wilson action in a stated small-field sector.
This retains non-Abelian compatibility in a local analytic estimate; it is
not a curvature-response contraction or an integrated-history lower barrier.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Finset
open scoped Classical Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonBianchi
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open WilsonBlockGauge.Periodic

section Group
variable {E : Type*} [Group E]
/-- Every face is transported to the same starting vertex. -/
def orientedFaces {L : ℕ} (U : Link L → E) (x : Site L) (μ ν ρ : Fin 4) : Fin 6 → E :=
  ![face U x μ ν,
    U (x,ν)*face U (next x ν) μ ρ*(U (x,ν))⁻¹,
    face U x ν ρ,
    (U (x,ρ)*face U (next x ρ) μ ν*(U (x,ρ))⁻¹)⁻¹,
    (face U x μ ρ)⁻¹,
    (U (x,μ)*face U (next x μ) ν ρ*(U (x,μ))⁻¹)⁻¹]

theorem product_orientedFaces {L : ℕ} (U : Link L → E) (x : Site L) (μ ν ρ : Fin 4) :
    (List.ofFn (orientedFaces U x μ ν ρ)).prod=1 := by
  simp only [orientedFaces,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,
    Matrix.cons_val_zero,Matrix.cons_val_succ,face,next_comm x μ ν,next_comm x μ ρ,next_comm x ν ρ]
  group
end Group

/-- Chord lengths of an ordered product satisfy the exact triangle bound. -/
lemma norm_product_sub_one_le (qs : List SU2) :
    ‖quaternion qs.prod-1‖≤(qs.map (fun q => ‖quaternion q-1‖)).sum := by
  induction qs with
  | nil => simp [quaternion_one]
  | cons q qs ih =>
    rw [List.prod_cons,quaternion_mul,List.map_cons,List.sum_cons]
    have he : quaternion q*quaternion qs.prod-1=
        quaternion q*(quaternion qs.prod-1)+(quaternion q-1) := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖quaternion q*(quaternion qs.prod-1)‖+‖quaternion q-1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul,norm_quaternion,one_mul];linarith

/-- The linearized product constraint has a quadratic remainder. -/
lemma norm_product_linear_error_le (qs : List SU2) :
    ‖(qs.map (fun q => quaternion q-1)).sum-(quaternion qs.prod-1)‖≤
      ((qs.map (fun q => ‖quaternion q-1‖)).sum)^2/2 := by
  induction qs with
  | nil => simp [quaternion_one]
  | cons q qs ih =>
    simp only [List.prod_cons,quaternion_mul,List.map_cons,List.sum_cons]
    have he : quaternion q-1+(qs.map (fun q => quaternion q-1)).sum-
        (quaternion q*quaternion qs.prod-1)=
        ((qs.map (fun q => quaternion q-1)).sum-(quaternion qs.prod-1))-
          (quaternion q-1)*(quaternion qs.prod-1) := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖(qs.map (fun q => quaternion q-1)).sum-(quaternion qs.prod-1)‖+
          ‖(quaternion q-1)*(quaternion qs.prod-1)‖ := norm_sub_le _ _
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left (norm_product_sub_one_le qs) (norm_nonneg (quaternion q-1))
        rw [norm_mul]
        nlinarith [sq_nonneg ‖quaternion q-1‖]

/-- Six ordered unit faces whose product is one obey a curvature-budget
constraint with no small-field or volume assumption. -/
theorem norm_face_sum_le (q : Fin 6 → SU2) (hq : (List.ofFn q).prod=1) :
    ‖∑ i, (quaternion (q i)-1)‖≤6*∑i, potential (q i) := by
  have he := norm_product_linear_error_le (List.ofFn q)
  rw [hq,quaternion_one,sub_self,sub_zero,List.map_ofFn,List.sum_ofFn,List.map_ofFn,List.sum_ofFn] at he
  simp only [Function.comp_apply] at he
  have hc := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin 6 => ‖quaternion (q i)-1‖)
  norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at hc
  simp_rw [norm_quaternion_sub_one_sq] at hc
  rw [←mul_sum] at hc
  linarith

/-- The imaginary quaternion projection, with the same norm as the three
real Lie colors. -/
def skew (q : ℍ) : ℍ := (1/2:ℝ) • (q-star q)

lemma norm_skew_le (q : ℍ) : ‖skew q‖≤‖q‖ := by
  rw [skew,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h := norm_sub_le q (star q)
  rw [Quaternion.norm_star] at h
  linarith

lemma skew_sum {ι : Type*} (s : Finset ι) (q : ι → ℍ) :
    skew (∑i∈s,q i)=∑i∈s,skew (q i) := by
  simp only [skew,star_sum,smul_sub,Finset.smul_sum,Finset.sum_sub_distrib]

lemma skew_sub_one (q : ℍ) : skew (q-1)=skew q := by
  unfold skew
  congr 1
  rw [star_sub,star_one]
  abel

lemma norm_skew_sq (q : ℍ) : ‖skew q‖^2=Quaternion.normSq q-q.re^2 := by
  rw [pow_two,←Quaternion.normSq_eq_norm_mul_self]
  simp only [Quaternion.normSq_def',skew,Quaternion.re_smul,Quaternion.re_sub,
    Quaternion.re_star,Quaternion.imI_smul,Quaternion.imI_sub,Quaternion.imI_star,
    Quaternion.imJ_smul,Quaternion.imJ_sub,Quaternion.imJ_star,Quaternion.imK_smul,
    Quaternion.imK_sub,Quaternion.imK_star]
  ring

/-- The Lie curvature retains the quadratic Wilson term exactly. At the
central element -1 it vanishes, so a small-field premise is essential for
the reverse comparison. -/
lemma norm_skew_potential (q : SU2) :
    ‖skew (quaternion q)‖^2=potential q*(2-potential q) := by
  rw [norm_skew_sq,normSq_quaternion]
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  ring

/-- The exact Bianchi compatibility defect is second order in curvature. -/
theorem skew_face_sum_le (q : Fin 6 → SU2) (hq : (List.ofFn q).prod=1) :
    ‖∑i,skew (quaternion (q i))‖≤6*∑i,potential (q i) := by
  have he : (∑i,skew (quaternion (q i)))=skew (∑i,(quaternion (q i)-1)) := by
    rw [skew_sum]
    simp only [skew_sub_one]
  rw [he]
  exact (norm_skew_le _).trans (norm_face_sum_le q hq)

lemma potential_inverse (q : SU2) : potential q⁻¹=potential q := by
  have h := congrArg (fun x : ℝ => x^2) (map_inv_eq_map WilsonBlockGauge.length q)
  simp only [WilsonBlockGauge.length_sq_potential] at h
  linarith

lemma potential_conjugate (g q : SU2) : potential (g*q*g⁻¹)=potential q := by
  have h := congrArg (fun x : ℝ => x^2) (WilsonBlockGauge.length_conjugate g q)
  simp only [WilsonBlockGauge.length_sq_potential] at h
  linarith

/-- Every source is one of the six original plaquettes, without a choice
of logarithm or a commuting-field substitution. -/
def cubeSourceCost {L : ℕ} (U : Link L → SU2) (x : Site L) (μ ν ρ : Fin 4) : ℝ :=
  potential (face U x μ ν)+potential (face U (next x ν) μ ρ)+potential (face U x ν ρ)+
    potential (face U (next x ρ) μ ν)+potential (face U x μ ρ)+potential (face U (next x μ) ν ρ)

lemma potential_orientedFaces_sum {L : ℕ} (U : Link L → SU2) (x : Site L) (μ ν ρ : Fin 4) :
    (∑i,potential (orientedFaces U x μ ν ρ i))=cubeSourceCost U x μ ν ρ := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,orientedFaces,Matrix.cons_val_zero,
    Matrix.cons_val_succ,cubeSourceCost,potential_inverse,potential_conjugate,add_zero]
  ring

/-- The signed covariant sum of the six imaginary plaquette variables. -/
def covariantDefect {L : ℕ} (U : Link L → SU2) (x : Site L) (μ ν ρ : Fin 4) : ℍ :=
  ∑i,skew (quaternion (orientedFaces U x μ ν ρ i))

/-- Parallel transports are those of the actual link field. The bound is
local and its coefficient precedes volume and the field. -/
theorem covariant_bianchi_error {L : ℕ} (U : Link L → SU2) (x : Site L) (μ ν ρ : Fin 4) :
    ‖covariantDefect U x μ ν ρ‖≤6*cubeSourceCost U x μ ν ρ := by
  have h := skew_face_sum_le (orientedFaces U x μ ν ρ) (product_orientedFaces U x μ ν ρ)
  rw [potential_orientedFaces_sum] at h
  exact h


section Wilson
open StrongCouplingCrossing

/-- Counting-sum energy of the three actual imaginary curvature colors. -/
def curvatureEnergy {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2) : ℝ :=
  ∑p : StrongCouplingCrossing.Plaquette 4 n,
    ‖skew (quaternion (holonomy (fun i => U (linkAt p i))))‖^2

lemma curvatureEnergy_nonneg {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2) :
    0≤curvatureEnergy U := sum_nonneg (fun _ _ => sq_nonneg _)

/-- Volume-independent identification of the actual Wilson and Lie
curvature norms, with the local potential radius explicit. -/
theorem curvatureEnergy_comparison {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2)
    {ε : ℝ} (hU : ∀ p : StrongCouplingCrossing.Plaquette 4 n,
      potential (holonomy (fun i => U (linkAt p i)))≤ε) :
    (2-ε)*SU2WilsonAssembly.ScaleTwo.totalAction n U≤curvatureEnergy U ∧
      curvatureEnergy U≤2*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  unfold curvatureEnergy
  simp_rw [norm_skew_potential]
  constructor
  · rw [mul_sum]
    apply sum_le_sum
    intro p _
    have h := (potential_bounds (holonomy (fun i => U (linkAt p i)))).1
    nlinarith [mul_nonneg h (sub_nonneg.mpr (hU p))]
  · rw [mul_sum]
    apply sum_le_sum
    intro p _
    nlinarith [sq_nonneg (potential (holonomy (fun i => U (linkAt p i))))]

theorem action_le_curvatureEnergy {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2)
    {ε : ℝ} (hε : ε≤1) (hU : ∀ p : StrongCouplingCrossing.Plaquette 4 n,
      potential (holonomy (fun i => U (linkAt p i)))≤ε) :
    SU2WilsonAssembly.ScaleTwo.totalAction n U≤curvatureEnergy U := by
  have h := (curvatureEnergy_comparison U hU).1
  have hn := SU2WilsonAssembly.ScaleTwo.totalAction_nonneg n U
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hε)]

lemma face_potential_le {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2)
    {ε : ℝ} (hU : ∀ p : StrongCouplingCrossing.Plaquette 4 n,
      potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (x : StrongCouplingCrossing.Site 4 n) (μ ν : Fin 4) (hμν : μ<ν) :
    potential (face U x μ ν)≤ε := by
  rw [face_eq_holonomy n U (x,⟨(μ,ν),hμν⟩)]
  exact hU _

lemma sum_face_potential_le {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2)
    (μ ν : Fin 4) (hμν : μ<ν) :
    (∑x : StrongCouplingCrossing.Site 4 n,potential (face U x μ ν))≤
      SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply,Fintype.sum_prod_type]
  apply sum_le_sum
  intro x _
  rw [face_eq_holonomy n U (x,⟨(μ,ν),hμν⟩)]
  let f : StrongCouplingCrossing.Plane 4 → ℝ := fun p =>
    potential (holonomy (fun i => U (linkAt (x,p) i)))
  exact Finset.single_le_sum (f:=f) (s:=univ) (a:=⟨(μ,ν),hμν⟩)
    (fun p _ => (potential_bounds (holonomy (fun i => U (linkAt (x,p) i)))).1) (mem_univ _)

lemma sum_face_shift {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2) (μ ν ρ : Fin 4) :
    (∑x : StrongCouplingCrossing.Site 4 n,potential (face U (next x ρ) μ ν))=
      ∑x : StrongCouplingCrossing.Site 4 n,potential (face U x μ ν) := by
  simp_rw [next_eq_step]
  exact Equiv.sum_comp (Equiv.addRight (StrongCouplingCrossing.step (n:=n) ρ))
    (fun x => potential (face U x μ ν))

lemma cubeSourceCost_nonneg {L : ℕ} (U : Link L → SU2) (x : Site L) (μ ν ρ : Fin 4) :
    0≤cubeSourceCost U x μ ν ρ := by
  unfold cubeSourceCost
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (potential_bounds _).1 (potential_bounds _).1) (potential_bounds _).1)
    (potential_bounds _).1) (potential_bounds _).1) (potential_bounds _).1

lemma cubeSourceCost_le {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2)
    {ε : ℝ} (hU : ∀ p : StrongCouplingCrossing.Plaquette 4 n,
      potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (x : StrongCouplingCrossing.Site 4 n) (μ ν ρ : Fin 4) (hμν : μ<ν) (hνρ : ν<ρ) :
    cubeSourceCost U x μ ν ρ≤6*ε := by
  have hμρ := hμν.trans hνρ
  have h0 := face_potential_le U hU x μ ν hμν
  have h1 := face_potential_le U hU (next x ν) μ ρ hμρ
  have h2 := face_potential_le U hU x ν ρ hνρ
  have h3 := face_potential_le U hU (next x ρ) μ ν hμν
  have h4 := face_potential_le U hU x μ ρ hμρ
  have h5 := face_potential_le U hU (next x μ) ν ρ hνρ
  dsimp only [cubeSourceCost]
  linarith

lemma sum_cubeSourceCost_le {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2)
    (μ ν ρ : Fin 4) (hμν : μ<ν) (hνρ : ν<ρ) :
    (∑x : StrongCouplingCrossing.Site 4 n,cubeSourceCost U x μ ν ρ)≤
      6*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  simp only [cubeSourceCost,sum_add_distrib,sum_face_shift]
  have h0 := sum_face_potential_le U μ ν hμν
  have h1 := sum_face_potential_le U μ ρ (hμν.trans hνρ)
  have h2 := sum_face_potential_le U ν ρ hνρ
  linarith

/-- A volume-uniform squared compatibility error for actual small Wilson
curvatures. The only premise is the stated local plaquette bound. -/
theorem covariant_bianchi_squared_sum_le {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2)
    {ε : ℝ} (hε : 0≤ε) (hU : ∀ p : StrongCouplingCrossing.Plaquette 4 n,
      potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (μ ν ρ : Fin 4) (hμν : μ<ν) (hνρ : ν<ρ) :
    (∑x : StrongCouplingCrossing.Site 4 n,‖covariantDefect U x μ ν ρ‖^2)≤
      1296*ε*SU2WilsonAssembly.ScaleTwo.totalAction n U := by
  have hp (x : StrongCouplingCrossing.Site 4 n) :
      ‖covariantDefect U x μ ν ρ‖^2≤216*ε*cubeSourceCost U x μ ν ρ := by
    have h := covariant_bianchi_error U x μ ν ρ
    have hn := norm_nonneg (covariantDefect U x μ ν ρ)
    have hs := cubeSourceCost_nonneg U x μ ν ρ
    have hu := cubeSourceCost_le U hU x μ ν ρ hμν hνρ
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hu)]
  calc
    _ ≤ ∑x : StrongCouplingCrossing.Site 4 n,216*ε*cubeSourceCost U x μ ν ρ := sum_le_sum (fun x _ => hp x)
    _ = (216*ε)*∑x : StrongCouplingCrossing.Site 4 n,cubeSourceCost U x μ ν ρ := by rw [mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (sum_cubeSourceCost_le U μ ν ρ hμν hνρ) (by positivity : 0≤216*ε)
      nlinarith

/-- In the potential-one sector, the actual covariant compatibility error
is small relative to the complete three-color curvature energy. -/
theorem covariant_bianchi_relative {n : ℕ} (U : StrongCouplingCrossing.Link 4 n → SU2)
    {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1)
    (hU : ∀ p : StrongCouplingCrossing.Plaquette 4 n,
      potential (holonomy (fun i => U (linkAt p i)))≤ε)
    (μ ν ρ : Fin 4) (hμν : μ<ν) (hνρ : ν<ρ) :
    (∑x : StrongCouplingCrossing.Site 4 n,‖covariantDefect U x μ ν ρ‖^2)≤
      1296*ε*curvatureEnergy U :=
  (covariant_bianchi_squared_sum_le U hε hU μ ν ρ hμν hνρ).trans
    (mul_le_mul_of_nonneg_left (action_le_curvatureEnergy U hε1 hU) (by positivity))
end Wilson

end Mettapedia.QuantumTheory.YangMills.WilsonBianchi
