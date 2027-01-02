import Mettapedia.QuantumTheory.YangMills.WilsonGaugeHessian
import Mettapedia.QuantumTheory.YangMills.MaxwellAffineGauge
import Mettapedia.QuantumTheory.YangMills.WilsonLocalResponse

/-!
# Affine subtraction for the six physical SU(2) plaquettes

Use a triangular potential to lift the six curls. At an anchor all six
face holonomies transform under the same color rotation. On a lifted
patch, potentials of constant curl differ from the lift by an actual
site gradient. This applies also to the affine chart of a local path gauge.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped Quaternion ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonAffineExtraction

open StrongCouplingCrossing (Plane Link Site step linkAt holonomy)
open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonCurvatureChart WilsonGaugeHessian
open SU2WilsonAveragedHaarFrames (adjointEquiv)
open MaxwellAffineGauge (Inside axis affine path localField local_bound)
open MaxwellSmoothedGauge (curvature D)
open Mettapedia.Analysis.QuadraticExtraction

abbrev Point := Fin 4 → ℤ
abbrev Forms := Plane 4 → Vector

def radius (x : Point) := univ.sup fun i => (x i).natAbs

theorem inside (x : Point) : Inside x (radius x) := by
  intro i
  have hh : (x i).natAbs ≤ radius x := le_sup (f := fun i => (x i).natAbs) (mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hh

variable {α : Type*}

/-- The four reads per face must have the stated positions and directions
on the cover. The other links are arbitrary. -/
structure Patch (α : Type*) where
  x : α → Point
  dir : α → Fin 4
  read : Plane 4 → Fin 4 → α
  atFace : ∀ p : Plane 4, (fun j => (x (read p j), dir (read p j))) =
    ![(0,p.1.1),(axis p.1.1,p.1.2),(axis p.1.2,p.1.1),(0,p.1.2)]

def pos {n : ℕ} (o : Site 4 n) (a : Link 4 n) : Point :=
  fun i => (a.1 i - o i).valMinAbs

def torus {n : ℕ} (o : Site 4 n) : Patch (Link 4 n) where
  x := pos o
  dir := Prod.snd
  read p := linkAt (o,p)
  atFace p := by
    have he (a : Fin 4) : pos o (o,a) = 0 := by funext i; simp [pos]
    have hs (a b : Fin 4) : pos o (o + step a,b) = axis a := by
      funext i
      have hh : (1 : ZMod (n+3)).valMinAbs = 1 := by
        simpa using ZMod.valMinAbs_natCast_of_le_half (show 1 ≤ (n+3)/2 by omega)
      by_cases h : i = a <;> simp [pos,step,axis,h,hh]
    funext j
    fin_cases j <;> simp [linkAt,he,hs]

def entry (i j : Fin 4) : Forms →L[ℝ] Vector :=
  if h : i < j then ContinuousLinearMap.proj ⟨(i,j),h⟩ else 0

def potential (x : Point) (j : Fin 4) : Forms →L[ℝ] Vector :=
  ∑ i, (x i:ℝ) • entry i j

theorem potential_step (k : Forms) (x : Point) (i j : Fin 4) :
    potential (x + axis i) j k = potential x j k + entry i j k := by
  simp only [potential,Pi.add_apply,Int.cast_add,_root_.sum_apply,smul_apply,add_smul,sum_add_distrib,axis]
  simp [Pi.single_apply,ite_smul]

theorem potential_norm (k : Forms) (x : Point) (j : Fin 4) :
    ‖potential x j k‖ ≤ (1+(radius x:ℝ))^2 * (4*‖k‖) := by
  rw [potential,_root_.sum_apply]
  refine (norm_sum_le ..).trans ?_
  have hi (i : Fin 4) : ‖((x i:ℝ) • entry i j) k‖ ≤ (1+(radius x:ℝ))^2 * ‖k‖ := by
    change ‖(x i:ℝ) • entry i j k‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    have h : ((x i).natAbs : ℝ) ≤ radius x := by
      exact_mod_cast (show (x i).natAbs ≤ radius x from le_sup (f := fun i => (x i).natAbs) (mem_univ i))
    refine mul_le_mul (by nlinarith) ?_ (norm_nonneg _) (sq_nonneg _)
    unfold entry
    split
    · exact norm_le_pi_norm k _
    · simp
  refine (sum_le_sum (fun i _ => hi i)).trans_eq ?_
  simp
  ring


def uniform (k : Forms) (x : Point) (j : Fin 4) := potential x j k

/-- The order i,j of the path-gauge curvature is opposite to the
orientation of the plaquette with first direction i and second j. -/
theorem uniform_curl (k : Forms) (x : Point) (i j : Fin 4) :
    curvature axis (uniform k) x i j = entry j i k - entry i j k := by
  simp only [curvature,uniform,potential_step]
  abel

theorem uniform_oriented (k : Forms) (x : Point) (p : Plane 4) :
    curvature axis (uniform k) x p.1.2 p.1.1 = k p := by
  simp only [uniform_curl,entry,dite_eq_left p.2,dite_eq_right (not_lt.mpr p.2.le)]
  simp

def ConstantCurl (u : Point → Fin 4 → Vector) : Prop :=
  ∀ x i j, curvature axis u x i j = curvature axis u 0 i j

theorem affine_constant (v : Point → Fin 4 → Vector) (l : List (Fin 4)) :
    ConstantCurl (affine v l) := by
  intro x i j
  simp only [curvature,MaxwellAffineGauge.affine_add]
  abel

def flux (u : Point → Fin 4 → Vector) : Forms :=
  fun p => curvature axis u 0 p.1.2 p.1.1

theorem exact_potential {u : Point → Fin 4 → Vector} (h : ConstantCurl u) :
    ∃ φ : Point → Vector, ∀ x i, u x i - uniform (flux u) x i = φ x - φ (x + axis i) := by
  let v := u - uniform (flux u)
  have he (x : Point) (i j : Fin 4) : curvature axis v x i j =
      curvature axis u x i j - curvature axis (uniform (flux u)) x i j := by
    simp only [v,curvature,Pi.sub_apply]
    abel
  have hz (y : Point) (i j : Fin 4) : curvature axis v y i j = 0 := by
    rcases lt_trichotomy j i with hj | rfl | hi
    · rw [he,h,uniform_oriented (flux u) y ⟨(j,i),hj⟩]
      exact sub_self _
    · simp [curvature]
    · have hs : curvature axis v y i j = -curvature axis v y j i := by
        unfold curvature; abel
      rw [hs,he,h,uniform_oriented (flux u) y ⟨(i,j),hi⟩]
      simp [flux]
  let l := List.finRange 4
  refine ⟨-path v l,fun x i => ?_⟩
  have hb := local_bound (v := v) l (μ := i) (by simp [l]) (inside x) le_rfl
    (fun y _ j => by simp [hz])
  simp only [mul_zero,norm_le_zero_iff,localField,D,sub_eq_zero] at hb
  change v x i = -path v l x - -path v l (x + axis i)
  rw [hb]
  abel

namespace Patch

variable (P : Patch α)

def weight (t : ℝ) (a : α) := t * (1+(radius (P.x a):ℝ))^2

theorem weight_pos {t : ℝ} (ht : 0 < t) (a : α) : 0 < P.weight t a := by
  unfold weight; positivity

theorem local_weight {t : ℝ} (ht : 0 < t) (p : Plane 4) (j : Fin 4) :
    ‖P.weight t (P.read p j)‖ ≤ 4*t := by
  have hr (i : Fin 4) : radius (axis i) ≤ 1 := by
    apply Finset.sup_le
    intro k _
    by_cases h : k = i <;> simp [axis,h]
  have h : (radius (P.x (P.read p j)) : ℝ) ≤ 1 := by
    have hh := congrArg Prod.fst (congrFun (P.atFace p) j)
    dsimp only at hh
    rw [hh]
    have hz : radius 0 = 0 := by simp [radius]
    fin_cases j <;> simp [hz,hr]
  rw [Real.norm_eq_abs,abs_of_pos (P.weight_pos ht _),weight]
  have hh : (1+(radius (P.x (P.read p j)):ℝ))^2 ≤ 4 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hh ht.le]

def sample (t : ℝ) (u : Point → Fin 4 → Vector) (a : α) :=
  (P.weight t a)⁻¹ • u (P.x a) (P.dir a)

variable [Fintype α]

def lift (t : ℝ) : Forms →L[ℝ] (α → Vector) :=
  ContinuousLinearMap.pi fun a => (P.weight t a)⁻¹ • potential (P.x a) (P.dir a)

omit [Fintype α] in
theorem lift_apply (t : ℝ) (k : Forms) : P.lift t k = P.sample t (uniform k) := rfl

theorem lift_norm {t : ℝ} (ht : 0 < t) : ‖P.lift t‖ ≤ 4/t := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro k
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  change ‖(P.weight t a)⁻¹ • potential (P.x a) (P.dir a) k‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (P.weight_pos ht a)),
    inv_mul_le_iff₀ (P.weight_pos ht a),weight]
  exact (potential_norm k _ _).trans_eq (by field_simp)


def endpt (a : α) := P.x a + axis (P.dir a)

def chart (t : ℝ) := face P.read ∘ angle (P.weight t)

theorem chart_smooth (t : ℝ) : ContDiff ℝ ω (P.chart t) := face_smooth _ _

omit [Fintype α] in
@[simp] theorem chart_zero (t : ℝ) : P.chart t 0 = 0 := by simp [chart]

theorem chart_derivative {t : ℝ} (ht : 0 < t) (u : Point → Fin 4 → Vector) :
    fderiv ℝ (P.chart t) 0 (P.sample t u) = flux u := by
  funext p
  have he (j : Fin 4) := congrArg (fun r => u r.1 r.2) (congrFun (P.atFace p) j)
  dsimp only at he
  rw [chart,curl]
  simp only [sample,smul_inv_smul₀ (P.weight_pos ht _).ne',he]
  simp [flux,curvature]

theorem right_inverse {t : ℝ} (ht : 0 < t) (k : Forms) :
    fderiv ℝ (P.chart t) 0 (P.lift t k) = k := by
  rw [lift_apply,chart_derivative P ht]
  exact funext (uniform_oriented k 0)

def kinetic (t : ℝ) (G : (α → SU2) → ℝ) := tensor (G ∘ angle (P.weight t)) (P.lift t)

def extracted (t : ℝ) (G : (α → SU2) → ℝ) (U : α → SU2) :=
  G U - G 1 - quadratic (P.kinetic t G) (face P.read) U

variable {G : (α → SU2) → ℝ} {t : ℝ}

theorem split (t : ℝ) (G : (α → SU2) → ℝ) (U : α → SU2) :
    G U = G 1 + quadratic (P.kinetic t G) (face P.read) U + P.extracted t G U := by
  unfold extracted; abel

theorem residual_eq (t : ℝ) (G : (α → SU2) → ℝ) :
    P.extracted t G ∘ angle (P.weight t) =
      residual (G ∘ angle (P.weight t)) (P.lift t) (P.chart t) := by
  funext x
  simp only [Function.comp_apply,extracted,Mettapedia.Analysis.QuadraticExtraction.residual,angle_zero]
  rfl

theorem projection (ht : 0 < t)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t))) :
    P.kinetic t (P.extracted t G) = 0 := by
  rw [kinetic,residual_eq]
  exact tensor_residual hf _ ((P.chart_smooth t).of_le (by simp))
    (P.chart_zero t) (P.right_inverse ht)

theorem vanishing (ht : 0 < t) (h : Invariant P.x P.endpt G)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t))) :
    P.extracted t G 1 = 0 ∧ fderiv ℝ (P.extracted t G ∘ angle (P.weight t)) 0 = 0 := by
  have hh := residual_origin hf (P.lift t) ((P.chart_smooth t).of_le (by simp)) (P.chart_zero t)
  rw [← residual_eq,Function.comp_apply,angle_zero,h.at_origin
    (pullback_regular (fun a => (P.weight_pos ht a).ne') hf)] at hh
  exact hh

private theorem null (ht : 0 < t) (h : Invariant P.x P.endpt G)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t))) {u : Point → Fin 4 → Vector}
    (hu : ConstantCurl u) (z : α → Vector) :
    fderiv ℝ (fderiv ℝ (G ∘ angle (P.weight t))) 0
      (P.sample t u - P.lift t (fderiv ℝ (P.chart t) 0 (P.sample t u))) z = 0 := by
  obtain ⟨φ,hφ⟩ := exact_potential hu
  have he : P.sample t u - P.lift t (fderiv ℝ (P.chart t) 0 (P.sample t u)) =
      scaledGradient P.x P.endpt (P.weight t) φ := by
    funext a
    rw [chart_derivative P ht,lift_apply,Pi.sub_apply,sample,sample,← smul_sub,hφ]
    rfl
  rw [he,h.null (fun a => (P.weight_pos ht a).ne') hf]
  rfl

/-- All potentials of spatially constant curl, in particular all affine
directions, independently in each argument. -/
theorem affine_null (ht : 0 < t) (h : Invariant P.x P.endpt G)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t))) {u v : Point → Fin 4 → Vector}
    (hu : ConstantCurl u) (hv : ConstantCurl v) :
    fderiv ℝ (fderiv ℝ (P.extracted t G ∘ angle (P.weight t))) 0
      (P.sample t u) (P.sample t v) = 0 := by
  rw [residual_eq]
  exact cancel hf _ ((P.chart_smooth t).of_le (by simp)) (P.chart_zero t) _ _
    (P.null ht h hf hu) (P.null ht h hf hv)


private theorem lift_colors (t : ℝ) (g : SU2) (k : Forms) :
    P.lift t (colors _ g k) = colors _ g (P.lift t k) := by
  have he (i j : Fin 4) : entry i j (colors _ g k) = adjointEquiv g (entry i j k) := by
    unfold entry
    split
    · rfl
    · simp
  funext a
  rw [lift_apply,colors_apply,lift_apply]
  simp only [sample,uniform,potential,_root_.sum_apply,smul_apply,he,map_smul,map_sum]

theorem kinetic_colors (h : Invariant P.x P.endpt G)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t))) (g : SU2) (k z : Forms) :
    P.kinetic t G (colors _ g k) (colors _ g z) = P.kinetic t G k z := by
  simp only [kinetic,tensor,ContinuousLinearMap.bilinearComp_apply,lift_colors]
  exact h.colors_hessian hf g _ _

omit [Fintype α] in
theorem gauge_faces (g : Point → SU2) (U : α → SU2) :
    face P.read (fun a => g (P.x a) * U a * (g (P.endpt a))⁻¹) =
      colors _ (g 0) (face P.read U) := by
  funext p
  have hx (j : Fin 4) := congrArg Prod.fst (congrFun (P.atFace p) j)
  have hd (j : Fin 4) := congrArg Prod.snd (congrFun (P.atFace p) j)
  dsimp only at hx hd
  rw [colors_apply,face,face,← vector_conjugate]
  refine congrArg vector ?_
  simp [holonomy,endpt,hx,hd]
  rw [add_comm (axis p.1.1) (axis p.1.2)]
  group

theorem invariant (t : ℝ) (h : Invariant P.x P.endpt G)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t))) :
    Invariant P.x P.endpt (P.extracted t G) := by
  intro g U
  rw [extracted,extracted,h g U,quadratic,quadratic,P.gauge_faces,P.kinetic_colors h hf]

theorem kinetic_bound (ht : 0 < t) {C : ℝ}
    (hc : ‖iteratedFDeriv ℝ 2 (G ∘ angle (P.weight t)) 0‖ ≤ C) :
    ‖P.kinetic t G‖ ≤ 16*C/t^2 := by
  exact (tensor_bound _ _ hc (P.lift_norm ht)).trans_eq (by ring)

theorem extracted_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : 0 < t) (ht' : t ≤ 1) {C : ℝ} (hc : ‖G 1‖ ≤ C)
    (hb : ‖iteratedFDeriv ℝ 2 (G ∘ angle (P.weight t)) 0‖ ≤ C)
    (U : α → SU2) (ls : List (α → E →L[ℝ] Vector)) (hs : ls.length ≤ 5)
    (hu : ∀ i, ‖quaternion (holonomy (U ∘ P.read i)) - 1‖ ≤ t)
    (hl : ∀ a L, L ∈ ls → ‖L a‖ ≤ P.weight t a)
    (hf : ContDiff ℝ 5 (G ∘ rotate U ls))
    {k : ℕ} (hk : k ≤ 5) (hF : ‖iteratedFDeriv ℝ k (G ∘ rotate U ls) 0‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (P.extracted t G ∘ rotate U ls) 0‖ ≤ (2+8*160^5)*C := by
  refine WilsonCurvatureChart.remove U P.read ls ht ht' hs hu ?_ hc hf
    (P.kinetic_bound ht hb) hk hF
  intro i j L hL
  exact (hl _ L hL).trans ((Real.le_norm_self _).trans (P.local_weight ht i j))


/-- The two tests required in the affine comparison are independently
drawn from the operator-valued patch used by the local axial gauge. -/
theorem patch_null {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ht : 0 < t) (h : Invariant P.x P.endpt G)
    (hf : ContDiff ℝ 2 (G ∘ angle (P.weight t)))
    (v : Point → Fin 4 → F →L[ℝ] Vector) (l : List (Fin 4)) (y z : F) :
    fderiv ℝ (fderiv ℝ (P.extracted t G ∘ angle (P.weight t))) 0
      (MaxwellAffineGauge.patch P.x P.dir (radius ∘ P.x) (affine v l) y)
      (MaxwellAffineGauge.patch P.x P.dir (radius ∘ P.x) (affine v l) z) = 0 := by
  let u (q : F) (x : Point) (j : Fin 4) := t • affine v l x j q
  have he (q : F) : MaxwellAffineGauge.patch P.x P.dir (radius ∘ P.x) (affine v l) q =
      P.sample t (u q) := by
    funext a
    change ((1+(radius (P.x a):ℝ))^2)⁻¹ • affine v l (P.x a) (P.dir a) q =
      (t*(1+(radius (P.x a):ℝ))^2)⁻¹ • (t • affine v l (P.x a) (P.dir a) q)
    rw [mul_inv_rev, mul_smul, inv_smul_smul₀ ht.ne']
  have hu (q : F) : ConstantCurl (u q) := by
    intro x i j
    simp only [curvature,u,MaxwellAffineGauge.affine_add,add_apply,smul_add]
    abel
  rw [he,he]
  exact P.affine_null ht h hf (hu y) (hu z)


open WilsonLocalResponse (DependsOn)

def reads [DecidableEq α] : Finset α :=
  univ.biUnion fun p => univ.image (P.read p)

theorem support [DecidableEq α] (t : ℝ) {S : Finset α} (hs : DependsOn S G) :
    DependsOn (S ∪ P.reads) (P.extracted t G) := by
  intro U V he
  have hh : face P.read U = face P.read V := by
    funext p
    have hu : U ∘ P.read p = V ∘ P.read p := by
      funext j
      exact he _ (mem_union_right _ (mem_biUnion.mpr
        ⟨p,mem_univ _,mem_image_of_mem _ (mem_univ j)⟩))
    unfold face; rw [hu]
  rw [extracted,extracted,hs U V (fun a ha => he a (mem_union_left _ ha)),quadratic,quadratic,hh]

end Patch

open WilsonDyadicGeometry (gaugeAct)
open WilsonLocalResponse (DependsOn)

variable {n : ℕ} (o : Site 4 n) {G : (Link 4 n → SU2) → ℝ}

theorem endpoint (a : Link 4 n) (ha : 2*radius (pos o a) + 2 < n+3) :
    pos o (a.1 + step a.2, a.2) = (torus o).endpt a := by
  funext i
  have hh := abs_le.mp (inside (pos o a) i)
  change (a.1 i + step a.2 i - o i).valMinAbs = pos o a i + axis a.2 i
  apply (ZMod.valMinAbs_spec _ _).mpr
  constructor
  · have hs : ((axis a.2 i : ℤ) : ZMod (n+3)) = step a.2 i := by
      by_cases h : i = a.2 <;> simp [axis,h,step]
    rw [Int.cast_add,hs,pos,ZMod.coe_valMinAbs]
    abel
  · have hs : axis a.2 i = 1 ∨ axis a.2 i = 0 := by
      by_cases h : i = a.2 <;> simp [axis,h]
    rw [Set.mem_Ioc]
    omega

/-- Only links actually read by the input need to fit inside the cut.
The retained tensor reads the four-link stencils at the anchor. -/
theorem lift_invariant {S : Finset (Link 4 n)} (hs : DependsOn S G)
    (hr : ∀ a ∈ S, 2*radius (pos o a) + 2 < n+3)
    (hg : ∀ g U, G (gaugeAct g U) = G U) :
    Invariant (torus o).x (torus o).endpt G := by
  intro g U
  let h (z : Site 4 n) := g (pos o (z,0))
  refine Eq.trans (hs _ (gaugeAct h U) ?_) (hg _ _)
  intro a ha
  rw [WilsonDyadicGeometry.gaugeAct,← endpoint o a (hr a ha)]
  rfl

theorem periodic_of_lifted (h : Invariant (torus o).x (torus o).endpt G)
    (g : Site 4 n → SU2) (U : Link 4 n → SU2) :
    G (gaugeAct g U) = G U := by
  let b (x : Point) : Site 4 n := o + fun i => (x i : ZMod (n+3))
  have hx (a : Link 4 n) : b ((torus o).x a) = a.1 := by
    funext i
    change o i + ((a.1 i-o i).valMinAbs : ZMod (n+3)) = _
    rw [ZMod.coe_valMinAbs]; abel
  have hy (a : Link 4 n) : b ((torus o).endpt a) = a.1 + step a.2 := by
    rw [← hx a]
    change b (pos o a + axis a.2) = b (pos o a) + step a.2
    funext i
    by_cases h : i = a.2 <;> simp [b,step,axis,h,add_assoc]
  have hh := h (g ∘ b) U
  simp only [Function.comp_apply,hx,hy] at hh
  exact hh

end Mettapedia.QuantumTheory.YangMills.WilsonAffineExtraction
