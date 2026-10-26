import Mettapedia.QuantumTheory.YangMills.WilsonGaugeAverage
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRelativeEntropy

/-!
# Local gauge-invariant responses in a spatial curvature norm

An interaction supported in a translated nonwrapping box of integer radius
`R < n+3` is invariant under a concrete coordinate-path gauge crop of an
actual SU(2) Cartan profile. A finite Stokes identity on the orthant gives
an explicit source-mass-to-curvature comparison with cost
`64 * R^2 * (R+1)^4`. It includes boxes crossing a periodic seam.

For a family of such terms centered at every site, a source second-response
bound `C` gives the Maxwell-relative constant
`1024 * C * R^2 * (R+1)^8`. A fixed exponential radius weight absorbs the
polynomial, with `spatialResponseConstant eta = 1024 * 10! / eta^10` before
the radius and volume. Finite families retain their exact weighted budget.
The existence statements include the C2 premise and certify genuine second
derivatives. The actual Wilson plaquette supplies a nonzero calibration.

These are flat-background, single-Cartan-color response comparisons of
functions on full SU(2) fields. No integrated field is restricted to a
Cartan subgroup. Existence and bounds of a generated local interaction
decomposition, mixed-color responses, nonlinear background estimates and
the actual conditional score variance remain separate obligations.
Wrapping holonomy interactions are retained: contractible local terms are
exactly insensitive to constant Cartan flat profiles.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
noncomputable section
open Finset Set MeasureTheory
open scoped Classical Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonLocalGaugeCurvature
namespace Orthant
abbrev Vertex:=Fin 4 → ℕ
abbrev Field:=Vertex → Fin 4 → ℝ

def next (v : Vertex) (μ : Fin 4) : Vertex:=
  ![if μ=0 then v 0+1 else v 0,if μ=1 then v 1+1 else v 1,
    if μ=2 then v 2+1 else v 2,if μ=3 then v 3+1 else v 3]

def prefixPoint (v : Vertex) (μ : Fin 4) (j : ℕ) : Vertex:=
  ![if 0<μ then v 0 else if 0=μ then j else 0,
    if 1<μ then v 1 else if 1=μ then j else 0,
    if 2<μ then v 2 else if 2=μ then j else 0,
    if 3<μ then v 3 else if 3=μ then j else 0]

def potential (A : Field) (v : Vertex) : ℝ:=
  ∑μ : Fin 4,∑j∈range (v μ),A (prefixPoint v μ j) μ

def curl (A : Field) (v : Vertex) (μ ν : Fin 4) : ℝ:=
  A v μ+A (next v μ) ν-A (next v ν) μ-A v ν

private lemma range_diff (f : ℕ → ℝ) (n : ℕ) :
    (∑j∈range n,f j)-(∑j∈range n,f (j+1))=f 0-f n := by
  induction n with
  | zero=>simp
  | succ n ih=>simp only[sum_range_succ,ih];linarith only[ih]

/-- Exact coordinate-path Stokes identity, with no box-size parameter. -/
lemma stokes (A : Field) (v : Vertex) (μ : Fin 4) :
    A v μ-(potential A (next v μ)-potential A v)=
      -∑ν : Fin 4,if μ<ν then ∑j∈range (v ν),curl A (prefixPoint v ν j) μ ν else 0 := by
  have he : v=![v 0,v 1,v 2,v 3]:=by ext i;fin_cases i <;> rfl
  have h01:=range_diff (fun j=>A ![v 0,j,0,0] 0) (v 1)
  have h02:=range_diff (fun j=>A ![v 0,v 1,j,0] 0) (v 2)
  have h03:=range_diff (fun j=>A ![v 0,v 1,v 2,j] 0) (v 3)
  have h12:=range_diff (fun j=>A ![v 0,v 1,j,0] 1) (v 2)
  have h13:=range_diff (fun j=>A ![v 0,v 1,v 2,j] 1) (v 3)
  have h23:=range_diff (fun j=>A ![v 0,v 1,v 2,j] 2) (v 3)
  have htwo : (⟨2,by decide⟩:Fin 4)=2:=rfl
  have hthree : (⟨3,by decide⟩:Fin 4)=3:=rfl
  rw[he]
  fin_cases μ <;>
    norm_num [potential,next,prefixPoint,curl,Fin.sum_univ_four,sum_range_succ] <;>
    norm_num only[Fin.ext_iff,Fin.lt_def,Fin.val_add,Fin.coe_ofNat_eq_mod,
      Fin.val_zero,Fin.val_one,ite_true,ite_false,Matrix.vecCons,Matrix.vecHead,
      Matrix.vecTail] <;>
    norm_num <;>
    simp only[Nat.one_add,sum_range_succ,sum_add_distrib,sum_sub_distrib] <;>
    (try simp only[htwo,hthree]) <;> linarith only[h01,h02,h03,h12,h13,h23]
@[simp] lemma prefixPoint_apply (v : Vertex) (μ : Fin 4) (j : ℕ) (i : Fin 4) :
    prefixPoint v μ j i=if i<μ then v i else if i=μ then j else 0 := by
  fin_cases i <;> rfl

@[simp] lemma next_apply (v : Vertex) (μ i : Fin 4) :
    next v μ i=if μ=i then v i+1 else v i := by fin_cases i <;> rfl

abbrev BoxVertex (R : ℕ):=Fin 4 → Fin (R+1)
def boxNat {R : ℕ} (v : BoxVertex R) : Vertex:=fun i=>(v i).val

def curvatureEnergy (A : Field) (R : ℕ) : ℝ:=
  ∑v : BoxVertex R,∑μ : Fin 4,∑ν : Fin 4,
    if (v μ).val<R ∧ (v ν).val<R then (curl A (boxNat v) μ ν)^2 else 0

lemma curvatureEnergy_nonneg (A : Field) (R : ℕ) : 0≤curvatureEnergy A R := by
  unfold curvatureEnergy
  apply sum_nonneg
  intro v _
  apply sum_nonneg
  intro μ _
  apply sum_nonneg
  intro ν _
  split_ifs <;> positivity

private lemma curl_sq_le_energy (A : Field) {R : ℕ} (v : Vertex) (hv : ∀i,v i≤R)
    (μ ν : Fin 4) (hμ : v μ<R) (hν : v ν<R) : (curl A v μ ν)^2≤curvatureEnergy A R := by
  let w : BoxVertex R:=fun i=>⟨v i,by have h:=hv i;omega⟩
  have he : boxNat w=v:=rfl
  have hn (z : BoxVertex R) (ρ σ : Fin 4) :
      0≤ if (z ρ).val<R ∧ (z σ).val<R then (curl A (boxNat z) ρ σ)^2 else 0:=by
    split_ifs <;> positivity
  calc
    _=if (w μ).val<R ∧ (w ν).val<R then (curl A (boxNat w) μ ν)^2 else 0:=by
      rw[if_pos ⟨hμ,hν⟩,he]
    _≤∑σ : Fin 4,if (w μ).val<R ∧ (w σ).val<R then (curl A (boxNat w) μ σ)^2 else 0:=
      single_le_sum (fun σ _=>hn w μ σ) (mem_univ ν)
    _≤∑ρ : Fin 4,∑σ : Fin 4,if (w ρ).val<R ∧ (w σ).val<R then (curl A (boxNat w) ρ σ)^2 else 0:=
      single_le_sum (fun ρ _=>sum_nonneg (fun σ _=>hn w ρ σ)) (mem_univ μ)
    _≤curvatureEnergy A R:=
      single_le_sum (fun z _=>sum_nonneg (fun ρ _=>sum_nonneg (fun σ _=>hn z ρ σ))) (mem_univ w)

private lemma prefixPoint_bounded {R : ℕ} (v : BoxVertex R) (ν : Fin 4) {j : ℕ} (hj : j≤R) :
    ∀i,prefixPoint (boxNat v) ν j i≤R := by
  intro i
  rw[prefixPoint_apply]
  split_ifs
  · dsimp[boxNat];have h:=(v i).isLt;omega
  · exact hj
  · omega

private lemma prefix_curl_sq_le (A : Field) {R : ℕ} (v : BoxVertex R) (μ ν : Fin 4)
    (hμ : (v μ).val<R) (hmn : μ<ν) {j : ℕ} (hj : j<(v ν).val) :
    (curl A (prefixPoint (boxNat v) ν j) μ ν)^2≤curvatureEnergy A R := by
  have hjR : j<R:=by have h:=(v ν).isLt;omega
  apply curl_sq_le_energy A _ (prefixPoint_bounded v ν hjR.le)
  · simpa only[prefixPoint_apply,if_pos hmn,boxNat] using hμ
  · simpa only[prefixPoint_apply,lt_self_iff_false,if_false,ite_true] using hjR

/-- A polynomial local reconstruction estimate on an arbitrary finite box. -/
lemma residual_sq_le (A : Field) {R : ℕ} (v : BoxVertex R) (μ : Fin 4)
    (hμ : (v μ).val<R) :
    (A (boxNat v) μ-(potential A (next (boxNat v) μ)-potential A (boxNat v)))^2≤
      16*(R:ℝ)^2*curvatureEnergy A R := by
  rw[stokes,neg_sq]
  let b (ν : Fin 4):=if μ<ν then ∑j∈range (v ν).val,curl A (prefixPoint (boxNat v) ν j) μ ν else 0
  change (∑ν : Fin 4,b ν)^2≤_
  have he0:=curvatureEnergy_nonneg A R
  have hb (ν : Fin 4) : (b ν)^2≤(R:ℝ)^2*curvatureEnergy A R := by
    by_cases hmn : μ<ν
    · dsimp[b]
      rw[if_pos hmn]
      have hc:=sq_sum_le_card_mul_sum_sq (s:=range (v ν).val)
        (f:=fun j=>curl A (prefixPoint (boxNat v) ν j) μ ν)
      rw[card_range] at hc
      have hs : (∑j∈range (v ν).val,(curl A (prefixPoint (boxNat v) ν j) μ ν)^2)≤
          ((v ν).val:ℝ)*curvatureEnergy A R := by
        calc
          _≤∑j∈range (v ν).val,curvatureEnergy A R:=sum_le_sum
            (fun j hj=>prefix_curl_sq_le A v μ ν hμ hmn (mem_range.mp hj))
          _=_:=by simp
      have hR : ((v ν).val:ℝ)≤(R:ℝ):=by exact_mod_cast Nat.le_of_lt_succ (v ν).isLt
      have hRsq : ((v ν).val:ℝ)^2≤(R:ℝ)^2:=
        (sq_le_sq₀ (by positivity) (by positivity)).mpr hR
      calc
        _≤((v ν).val:ℝ)*(∑j∈range (v ν).val,(curl A (prefixPoint (boxNat v) ν j) μ ν)^2):=hc
        _≤((v ν).val:ℝ)*(((v ν).val:ℝ)*curvatureEnergy A R):=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _=((v ν).val:ℝ)^2*curvatureEnergy A R:=by ring
        _≤_:=mul_le_mul_of_nonneg_right hRsq he0
    · simp only[b,if_neg hmn,zero_pow (by decide : 2≠0)]
      positivity
  have hc:=sq_sum_le_card_mul_sum_sq (s:=univ) (f:=b)
  norm_num only[card_univ,Fintype.card_fin,Nat.cast_ofNat] at hc
  have hs : (∑ν : Fin 4,(b ν)^2)≤4*((R:ℝ)^2*curvatureEnergy A R) := by
    calc
      _≤∑ν : Fin 4,(R:ℝ)^2*curvatureEnergy A R:=sum_le_sum (fun ν _=>hb ν)
      _=_:=by simp
  nlinarith only[hc,hs]

end Orthant

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonBlockPilot SU2WilsonAveragedBlock
open SU2WilsonAveragedRelativeEntropy

abbrev Vertex (R : ℕ):=Orthant.BoxVertex R

def embedNat {n : ℕ} (x : Site 4 n) (v : Orthant.Vertex) : Site 4 n:=
  fun i=>x i+(v i:ZMod (n+3))

def embedVertex {n R : ℕ} (x : Site 4 n) (v : Vertex R) : Site 4 n:=
  embedNat x (Orthant.boxNat v)

lemma embedVertex_injective {n R : ℕ} (hR : R<n+3) (x : Site 4 n) :
    Function.Injective (embedVertex (R:=R) x) := by
  intro v w h
  ext i
  have hh : ((v i).val : ZMod (n+3))=(w i).val:=add_left_cancel (congrFun h i)
  have hv : (v i).val<n+3:=by have h:=(v i).isLt;omega
  have hw : (w i).val<n+3:=by have h:=(w i).isLt;omega
  simpa only[ZMod.val_natCast,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hw] using congrArg ZMod.val hh

def increment {R : ℕ} (v : Vertex R) (μ : Fin 4) (hv : (v μ).val<R) : Vertex R:=
  fun i=>if i=μ then ⟨(v μ).val+1,by omega⟩ else v i

lemma boxNat_increment {R : ℕ} (v : Vertex R) (μ : Fin 4) (hv : (v μ).val<R) :
    Orthant.boxNat (increment v μ hv)=Orthant.next (Orthant.boxNat v) μ := by
  ext i
  by_cases hi : i=μ
  · subst i
    simp only[Orthant.boxNat,increment,ite_true,Orthant.next_apply]
  · simp only[Orthant.boxNat,increment,if_neg hi,Orthant.next_apply,if_neg (Ne.symm hi)]

lemma embedNat_next {n : ℕ} (x : Site 4 n) (v : Orthant.Vertex) (μ : Fin 4) :
    embedNat x (Orthant.next v μ)=embedNat x v+step μ := by
  ext i
  by_cases hi : μ=i
  · subst i
    simp[embedNat,Orthant.next_apply,step,Nat.cast_add,add_assoc]
  · simp[embedNat,Orthant.next_apply,step,hi,Ne.symm hi]

lemma embedVertex_increment {n R : ℕ} (x : Site 4 n) (v : Vertex R) (μ : Fin 4)
    (hv : (v μ).val<R) :
    embedVertex x (increment v μ hv)=embedVertex x v+step μ := by
  unfold embedVertex
  rw[boxNat_increment,embedNat_next]

def localField {n : ℕ} (A : Link 4 n → ℝ) (x : Site 4 n) : Orthant.Field:=
  fun v μ=>A (embedNat x v,μ)

def cellPotential {n : ℕ} (R : ℕ) (A : Link 4 n → ℝ) (x : Site 4 n) : Site 4 n → ℝ:=
  Function.extend (embedVertex (R:=R) x)
    (fun v=>Orthant.potential (localField A x) (Orthant.boxNat v)) (fun _=>0)

lemma cellPotential_embed {n R : ℕ} (hR : R<n+3) (A : Link 4 n → ℝ)
    (x : Site 4 n) (v : Vertex R) :
    cellPotential R A x (embedVertex x v)=Orthant.potential (localField A x) (Orthant.boxNat v):=
  (embedVertex_injective hR x).extend_apply _ _ v

lemma gauge_residual_embed {n R : ℕ} (hR : R<n+3) (A : Link 4 n → ℝ)
    (x : Site 4 n) (v : Vertex R) (μ : Fin 4) (hv : (v μ).val<R) :
    A (embedVertex x v,μ)-WilsonMaxwellBlock.gradient (cellPotential R A x) (embedVertex x v,μ)=
      localField A x (Orthant.boxNat v) μ-
        (Orthant.potential (localField A x) (Orthant.next (Orthant.boxNat v) μ)-
          Orthant.potential (localField A x) (Orthant.boxNat v)) := by
  unfold WilsonMaxwellBlock.gradient
  rw[←embedVertex_increment x v μ hv,cellPotential_embed hR,cellPotential_embed hR,boxNat_increment]
  rfl

abbrev Edge (R : ℕ):={e : Vertex R×Fin 4 // (e.1 e.2).val<R}

def cellEdge {n R : ℕ} (x : Site 4 n) (e : Edge R) : Link 4 n:=
  (embedVertex x e.1.1,e.1.2)

/-- Every internal positive edge of the translated closed box. -/
def cellLinks {n : ℕ} (R : ℕ) (x : Site 4 n) : Finset (Link 4 n):=
  univ.image (cellEdge (R:=R) x)

lemma card_cellLinks_le {n : ℕ} (R : ℕ) (x : Site 4 n) :
    (cellLinks R x).card≤4*(R+1)^4 := by
  apply (card_image_le).trans
  have h:=Fintype.card_subtype_le (fun e : Vertex R×Fin 4=>(e.1 e.2).val<R)
  simpa only[card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Vertex,Orthant.BoxVertex,
    Nat.mul_comm] using h

/-- Gauge-fix the source within the box and crop it outside the interaction support. -/
def cleanSource {n : ℕ} (R : ℕ) (A : Link 4 n → ℝ) (x : Site 4 n) : Link 4 n → ℝ:=
  fun e=>if e∈cellLinks R x then A e-WilsonMaxwellBlock.gradient (cellPotential R A x) e else 0

/-- An exact equality of nonlinear SU(2) profiles, prior to differentiation. -/
lemma profile_clean {n : ℕ} (R : ℕ) (F : SU2WilsonAveragedBlock.Field n → ℝ)
    (x : Site 4 n) (hlocal : WilsonLocalResponse.DependsOn (cellLinks R x) F)
    (hgauge : ∀g U,F (gaugeAct g U)=F U) (A : Link 4 n → ℝ) (t : ℝ) :
    F (profileField n A t)=F (profileField n (cleanSource R A x) t) := by
  have he : A=(A-WilsonMaxwellBlock.gradient (cellPotential R A x))+
      WilsonMaxwellBlock.gradient (cellPotential R A x):=(sub_add_cancel A _).symm
  have h:=profileField_add_gradient n (A-WilsonMaxwellBlock.gradient (cellPotential R A x))
    (cellPotential R A x) t
  rw[←he] at h
  rw[h,hgauge]
  apply hlocal
  intro e he
  simp only[profileField,cleanSource,if_pos he,Pi.sub_apply]

def localCurvatureEnergy {n : ℕ} (R : ℕ) (A : Link 4 n → ℝ) (x : Site 4 n) : ℝ:=
  Orthant.curvatureEnergy (localField A x) R

lemma localCurvatureEnergy_nonneg {n : ℕ} (R : ℕ) (A : Link 4 n → ℝ) (x : Site 4 n) :
    0≤localCurvatureEnergy R A x:=Orthant.curvatureEnergy_nonneg _ _

lemma cleanSource_mass_le {n R : ℕ} (hR : R<n+3) (A : Link 4 n → ℝ) (x : Site 4 n) :
    (∑e : Link 4 n,(cleanSource R A x e)^2)≤
      (64*(R:ℝ)^2*(R+1)^4)*localCurvatureEnergy R A x := by
  have he0:=localCurvatureEnergy_nonneg R A x
  have hb (e : Link 4 n) (he : e∈cellLinks R x) :
      (cleanSource R A x e)^2≤16*(R:ℝ)^2*localCurvatureEnergy R A x := by
    obtain ⟨b,_,rfl⟩:=mem_image.mp he
    have hmem : (embedVertex x b.1.1,b.1.2)∈cellLinks R x:=by
      exact mem_image.mpr ⟨b,mem_univ b,rfl⟩
    simp only[cleanSource,cellEdge,if_pos hmem]
    rw[gauge_residual_embed hR A x b.1.1 b.1.2 b.2]
    exact Orthant.residual_sq_le (localField A x) b.1.1 b.1.2 b.2
  have hc : ((cellLinks R x).card:ℝ)≤4*(R+1:ℝ)^4:=by exact_mod_cast card_cellLinks_le R x
  calc
    _=∑e∈cellLinks R x,(cleanSource R A x e)^2:=by
      symm
      apply sum_subset (subset_univ _)
      intro e _ he
      simp[cleanSource,he]
    _≤∑e∈cellLinks R x,16*(R:ℝ)^2*localCurvatureEnergy R A x:=sum_le_sum hb
    _=((cellLinks R x).card:ℝ)*(16*(R:ℝ)^2*localCurvatureEnergy R A x):=by simp
    _≤(4*(R+1:ℝ)^4)*(16*(R:ℝ)^2*localCurvatureEnergy R A x):=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _=_:=by ring

/-- Termwise gauge invariance and contractible support turn a source-mass
second-response bound into a local curvature bound. -/
lemma second_response_le_curvature {n R : ℕ} (hR : R<n+3)
    (F : SU2WilsonAveragedBlock.Field n → ℝ) (x : Site 4 n)
    (hlocal : WilsonLocalResponse.DependsOn (cellLinks R x) F)
    (hgauge : ∀g U,F (gaugeAct g U)=F U) {C : ℝ} (hC : 0≤C)
    (hbound : ∀A : Link 4 n → ℝ,
      |deriv (deriv (fun t=>F (profileField n A t))) 0|≤C*(∑e,A e^2))
    (A : Link 4 n → ℝ) :
    |deriv (deriv (fun t=>F (profileField n A t))) 0|≤
      (64*C*(R:ℝ)^2*(R+1)^4)*localCurvatureEnergy R A x := by
  have he : (fun t=>F (profileField n A t))=(fun t=>F (profileField n (cleanSource R A x) t)):=
    funext (profile_clean R F x hlocal hgauge A)
  rw[he]
  exact (hbound _).trans ((mul_le_mul_of_nonneg_left (cleanSource_mass_le hR A x) hC).trans_eq (by ring))

/-- The C2 premise makes the bounded local response a genuine derivative. -/
lemma exists_curvature_second_response {n R : ℕ} (hR : R<n+3)
    (F : SU2WilsonAveragedBlock.Field n → ℝ) (x : Site 4 n)
    (hlocal : WilsonLocalResponse.DependsOn (cellLinks R x) F)
    (hgauge : ∀g U,F (gaugeAct g U)=F U) {C : ℝ} (hC : 0≤C)
    (hregular : ∀A : Link 4 n → ℝ,ContDiff ℝ 2 (fun t=>F (profileField n A t)))
    (hbound : ∀A : Link 4 n → ℝ,
      |deriv (deriv (fun t=>F (profileField n A t))) 0|≤C*(∑e,A e^2))
    (A : Link 4 n → ℝ) :
    ∃H : ℝ,HasDerivAt (deriv (fun t=>F (profileField n A t))) H 0 ∧
      |H|≤(64*C*(R:ℝ)^2*(R+1)^4)*localCurvatureEnergy R A x := by
  exact ⟨_,(hregular A).differentiable_deriv_two.differentiableAt.hasDerivAt,
    second_response_le_curvature hR F x hlocal hgauge hC hbound A⟩

/-- Scalar Maxwell energy without the conventional beta/2 factor. -/
def maxwellEnergy {n : ℕ} (A : Link 4 n → ℝ) : ℝ:=
  ∑p : Plaquette 4 n,(WilsonMaxwellBlock.curl A p)^2

@[simp] lemma maxwellEnergy_scaleTwo {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) :
    maxwellEnergy A=WilsonMaxwellBlock.curlEnergy A:=rfl

lemma maxwellEnergy_nonneg {n : ℕ} (A : Link 4 n → ℝ) : 0≤maxwellEnergy A:=by
  unfold maxwellEnergy;positivity

lemma localField_curl {n : ℕ} (A : Link 4 n → ℝ) (x : Site 4 n) (v : Orthant.Vertex)
    (μ ν : Fin 4) :
    Orthant.curl (localField A x) v μ ν=WilsonMaxwellBlock.curlAt A (embedNat x v) μ ν := by
  simp only[Orthant.curl,localField,embedNat_next,WilsonMaxwellBlock.curlAt]

lemma curlAt_swap {n : ℕ} (A : Link 4 n → ℝ) (x : Site 4 n) (μ ν : Fin 4) :
    WilsonMaxwellBlock.curlAt A x μ ν= -WilsonMaxwellBlock.curlAt A x ν μ := by
  unfold WilsonMaxwellBlock.curlAt;ring

lemma sum_curlAt_sq_le {n : ℕ} (A : Link 4 n → ℝ) (μ ν : Fin 4) :
    (∑x : Site 4 n,(WilsonMaxwellBlock.curlAt A x μ ν)^2)≤maxwellEnergy A := by
  have hordered (ρ σ : Fin 4) (h : ρ<σ) :
      (∑x : Site 4 n,(WilsonMaxwellBlock.curlAt A x ρ σ)^2)≤maxwellEnergy A := by
    let e : Site 4 n → Plaquette 4 n:=fun x=>(x,⟨(ρ,σ),h⟩)
    apply sum_le_sum_of_injOn e
    · intro x _ y _ he
      exact congrArg Prod.fst he
    · exact subset_univ _
    · intro x _;exact le_rfl
    · intro p _ _;exact sq_nonneg _
  rcases lt_trichotomy μ ν with h|h|h
  · exact hordered μ ν h
  · subst ν
    have he (x : Site 4 n) : WilsonMaxwellBlock.curlAt A x μ μ=0:=by
      unfold WilsonMaxwellBlock.curlAt;ring
    simpa only[he,zero_pow (by decide : 2≠0),sum_const_zero] using maxwellEnergy_nonneg A
  · simp_rw[curlAt_swap A _ μ ν,neg_sq]
    exact hordered ν μ h

lemma sum_localField_curl_sq_le {n : ℕ} (A : Link 4 n → ℝ) (v : Orthant.Vertex)
    (μ ν : Fin 4) :
    (∑x : Site 4 n,(Orthant.curl (localField A x) v μ ν)^2)≤maxwellEnergy A := by
  simp_rw[localField_curl]
  have he : (∑x : Site 4 n,(WilsonMaxwellBlock.curlAt A (embedNat x v) μ ν)^2)=
      ∑x : Site 4 n,(WilsonMaxwellBlock.curlAt A x μ ν)^2 := by
    exact Equiv.sum_comp (Equiv.addRight (fun i=>(v i:ZMod (n+3))))
      (fun z : Site 4 n=>(WilsonMaxwellBlock.curlAt A z μ ν)^2)
  rw[he]
  exact sum_curlAt_sq_le A μ ν

lemma sum_localCurvatureEnergy_le {n : ℕ} (R : ℕ) (A : Link 4 n → ℝ) :
    (∑x : Site 4 n,localCurvatureEnergy R A x)≤
      (16*(R+1:ℝ)^4)*maxwellEnergy A := by
  unfold localCurvatureEnergy Orthant.curvatureEnergy
  rw[sum_comm]
  calc
    _≤∑v : Vertex R,∑μ : Fin 4,∑ν : Fin 4,maxwellEnergy A:=by
      apply sum_le_sum
      intro v _
      rw[sum_comm]
      apply sum_le_sum
      intro μ _
      rw[sum_comm]
      apply sum_le_sum
      intro ν _
      by_cases h : (v μ).val<R ∧ (v ν).val<R
      · simp only[if_pos h]
        exact sum_localField_curl_sq_le A (Orthant.boxNat v) μ ν
      · simp only[if_neg h,sum_const_zero]
        exact maxwellEnergy_nonneg A
    _=_:=by simp[Vertex,Orthant.BoxVertex,Fintype.card_fun];ring

/-- Summing over all translated patches retains a volume-independent
polynomial radius cost, including nearby and coincident sources. -/
lemma sum_second_response_le_curvature {n R : ℕ} (hR : R<n+3)
    (F : Site 4 n → SU2WilsonAveragedBlock.Field n → ℝ)
    (hlocal : ∀x,WilsonLocalResponse.DependsOn (cellLinks R x) (F x))
    (hgauge : ∀x g U,F x (gaugeAct g U)=F x U) {C : ℝ} (hC : 0≤C)
    (hbound : ∀x (A : Link 4 n → ℝ),
      |deriv (deriv (fun t=>F x (profileField n A t))) 0|≤C*(∑e,A e^2))
    (A : Link 4 n → ℝ) :
    (∑x : Site 4 n,|deriv (deriv (fun t=>F x (profileField n A t))) 0|)≤
      (1024*C*(R:ℝ)^2*(R+1)^8)*maxwellEnergy A := by
  calc
    _≤∑x : Site 4 n,(64*C*(R:ℝ)^2*(R+1)^4)*localCurvatureEnergy R A x:=
      sum_le_sum (fun x _=>second_response_le_curvature hR (F x) x (hlocal x)
        (hgauge x) hC (hbound x) A)
    _=(64*C*(R:ℝ)^2*(R+1)^4)*(∑x : Site 4 n,localCurvatureEnergy R A x):=by rw[mul_sum]
    _≤(64*C*(R:ℝ)^2*(R+1)^4)*((16*(R+1:ℝ)^4)*maxwellEnergy A):=
      mul_le_mul_of_nonneg_left (sum_localCurvatureEnergy_le R A) (by positivity)
    _=_:=by ring

lemma exists_sum_curvature_second_response {n R : ℕ} (hR : R<n+3)
    (F : Site 4 n → SU2WilsonAveragedBlock.Field n → ℝ)
    (hlocal : ∀x,WilsonLocalResponse.DependsOn (cellLinks R x) (F x))
    (hgauge : ∀x g U,F x (gaugeAct g U)=F x U) {C : ℝ} (hC : 0≤C)
    (hregular : ∀x (A : Link 4 n → ℝ),ContDiff ℝ 2 (fun t=>F x (profileField n A t)))
    (hbound : ∀x (A : Link 4 n → ℝ),
      |deriv (deriv (fun t=>F x (profileField n A t))) 0|≤C*(∑e,A e^2))
    (A : Link 4 n → ℝ) :
    ∃H : ℝ,HasDerivAt (deriv (fun t=>∑x : Site 4 n,F x (profileField n A t))) H 0 ∧
      |H|≤(1024*C*(R:ℝ)^2*(R+1)^8)*maxwellEnergy A := by
  let f (x : Site 4 n) (t : ℝ):=F x (profileField n A t)
  have hd:=SU2WilsonAveragedHessian.hasDerivAt_deriv_sum f
    (fun x=>deriv (deriv (f x)) 0)
    (fun x=>Filter.Eventually.of_forall (fun t=>((hregular x A).differentiable (by norm_num)).differentiableAt))
    (fun x=>(hregular x A).differentiable_deriv_two.differentiableAt.hasDerivAt)
  refine ⟨_,hd,?_⟩
  exact (abs_sum_le_sum_abs _ _).trans (sum_second_response_le_curvature hR F hlocal hgauge hC hbound A)

lemma cleanSource_eq_zero_of_flat {n R : ℕ} (hR : R<n+3)
    (A : Link 4 n → ℝ) (x : Site 4 n) (hflat : localCurvatureEnergy R A x=0) :
    cleanSource R A x=0 := by
  have hm:=cleanSource_mass_le hR A x
  rw[hflat,mul_zero] at hm
  funext e
  have he : (cleanSource R A x e)^2≤0:=
    (single_le_sum (fun i _=>sq_nonneg (cleanSource R A x i)) (mem_univ e)).trans hm
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

/-- Local flat profiles are exactly gauge invisible on this contractible support. -/
lemma local_flat_profile {n R : ℕ} (hR : R<n+3)
    (F : SU2WilsonAveragedBlock.Field n → ℝ) (x : Site 4 n)
    (hlocal : WilsonLocalResponse.DependsOn (cellLinks R x) F)
    (hgauge : ∀g U,F (gaugeAct g U)=F U) (A : Link 4 n → ℝ)
    (hflat : localCurvatureEnergy R A x=0) (t : ℝ) : F (profileField n A t)=F 1 := by
  rw[profile_clean R F x hlocal hgauge A t,cleanSource_eq_zero_of_flat hR A x hflat]
  have he : profileField n 0 t=1 := by funext e;simp[profileField]
  rw[he]

lemma localCurvatureEnergy_constant {n : ℕ} (R : ℕ) (a : Fin 4 → ℝ) (x : Site 4 n) :
    localCurvatureEnergy R (fun e=>a e.2) x=0 := by
  have he (v : Orthant.Vertex) (μ ν : Fin 4) :
      Orthant.curl (localField (fun e : Link 4 n=>a e.2) x) v μ ν=0 := by
    unfold Orthant.curl localField;ring
  simp[localCurvatureEnergy,Orthant.curvatureEnergy,he]

/-- Periodic winding holonomies do not change a contractible local interaction. -/
lemma constant_profile_invisible {n R : ℕ} (hR : R<n+3)
    (F : SU2WilsonAveragedBlock.Field n → ℝ) (x : Site 4 n)
    (hlocal : WilsonLocalResponse.DependsOn (cellLinks R x) F)
    (hgauge : ∀g U,F (gaugeAct g U)=F U) (a : Fin 4 → ℝ) (t : ℝ) :
    F (profileField n (fun e=>a e.2) t)=F 1 :=
  local_flat_profile hR F x hlocal hgauge _ (localCurvatureEnergy_constant R a x) t

/-- Constant chosen before every radius, volume and finite interaction family. -/
def spatialResponseConstant (η : ℝ) : ℝ:=1024*(Nat.factorial 10:ℝ)/η^10

lemma spatialResponseConstant_pos {η : ℝ} (hη : 0<η) : 0<spatialResponseConstant η := by
  unfold spatialResponseConstant;positivity

lemma radius_factor_le_exp {η : ℝ} (hη : 0<η) (R : ℕ) :
    1024*(R:ℝ)^2*(R+1)^8≤spatialResponseConstant η*Real.exp (η*(R+1)) := by
  have hr : (R:ℝ)^2≤(R+1:ℝ)^2:=by nlinarith only[(show 0≤(R:ℝ) by positivity)]
  have hp:=Real.pow_div_factorial_le_exp (η*(R+1)) (by positivity) 10
  have hf : 0<(Nat.factorial 10:ℝ):=by norm_num
  have hp':=(div_le_iff₀ hf).mp hp
  rw[mul_pow] at hp'
  have hpow : (R+1:ℝ)^10≤((Nat.factorial 10:ℝ)/η^10)*Real.exp (η*(R+1)) := by
    apply le_of_mul_le_mul_left ?_ (pow_pos hη 10)
    calc
      _≤Real.exp (η*(R+1))*(Nat.factorial 10:ℝ):=hp'
      _=η^10*(((Nat.factorial 10:ℝ)/η^10)*Real.exp (η*(R+1))):=by field_simp
  calc
    _≤1024*(R+1:ℝ)^2*(R+1)^8:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num)) (by positivity)
    _=1024*(R+1:ℝ)^10:=by ring
    _≤1024*(((Nat.factorial 10:ℝ)/η^10)*Real.exp (η*(R+1))):=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    _=_:=by unfold spatialResponseConstant;ring

/-- The fixed exponential radius budget pays the complete summed
Cartan second response of any finite supported interaction family. -/
lemma weighted_curvature_bound {ι : Type*} [Fintype ι] {η : ℝ} (hη : 0<η)
    {n : ℕ} (R : ι → ℕ) (hR : ∀i,R i<n+3)
    (F : ι → Site 4 n → SU2WilsonAveragedBlock.Field n → ℝ)
    (hlocal : ∀i x,WilsonLocalResponse.DependsOn (cellLinks (R i) x) (F i x))
    (hgauge : ∀i x g U,F i x (gaugeAct g U)=F i x U)
    (C : ι → ℝ) (hC : ∀i,0≤C i)
    (hbound : ∀i x (A : Link 4 n → ℝ),
      |deriv (deriv (fun t=>F i x (profileField n A t))) 0|≤C i*(∑e,A e^2))
    (A : Link 4 n → ℝ) :
    (∑i,∑x : Site 4 n,|deriv (deriv (fun t=>F i x (profileField n A t))) 0|)≤
      spatialResponseConstant η*(∑i,C i*Real.exp (η*(R i+1)))*maxwellEnergy A := by
  calc
    _≤∑i,(1024*C i*(R i:ℝ)^2*(R i+1)^8)*maxwellEnergy A:=
      sum_le_sum (fun i _=>sum_second_response_le_curvature (hR i) (F i) (hlocal i)
        (hgauge i) (hC i) (hbound i) A)
    _≤∑i,(spatialResponseConstant η*(C i*Real.exp (η*(R i+1))))*maxwellEnergy A:=by
      apply sum_le_sum
      intro i _
      have h:=mul_le_mul_of_nonneg_left (radius_factor_le_exp hη (R i)) (hC i)
      apply mul_le_mul_of_nonneg_right _ (maxwellEnergy_nonneg A)
      nlinarith only[h]
    _=_:=by simp only[←mul_sum,←sum_mul]

/-- A genuine second derivative of the full finite interaction sum, with
its exact spatially weighted source budget retained. -/
lemma exists_weighted_curvature_second_response {ι : Type*} [Fintype ι]
    {η : ℝ} (hη : 0<η) {n : ℕ} (R : ι → ℕ) (hR : ∀i,R i<n+3)
    (F : ι → Site 4 n → SU2WilsonAveragedBlock.Field n → ℝ)
    (hlocal : ∀i x,WilsonLocalResponse.DependsOn (cellLinks (R i) x) (F i x))
    (hgauge : ∀i x g U,F i x (gaugeAct g U)=F i x U)
    (C : ι → ℝ) (hC : ∀i,0≤C i)
    (hregular : ∀i x (A : Link 4 n → ℝ),ContDiff ℝ 2 (fun t=>F i x (profileField n A t)))
    (hbound : ∀i x (A : Link 4 n → ℝ),
      |deriv (deriv (fun t=>F i x (profileField n A t))) 0|≤C i*(∑e,A e^2))
    (A : Link 4 n → ℝ) :
    ∃H : ℝ,HasDerivAt (deriv (fun t=>∑i,∑x : Site 4 n,F i x (profileField n A t))) H 0 ∧
      |H|≤spatialResponseConstant η*(∑i,C i*Real.exp (η*(R i+1)))*maxwellEnergy A := by
  let f (p : ι×Site 4 n) (t : ℝ):=F p.1 p.2 (profileField n A t)
  have hd:=SU2WilsonAveragedHessian.hasDerivAt_deriv_sum f
    (fun p=>deriv (deriv (f p)) 0)
    (fun p=>Filter.Eventually.of_forall (fun t=>((hregular p.1 p.2 A).differentiable (by norm_num)).differentiableAt))
    (fun p=>(hregular p.1 p.2 A).differentiable_deriv_two.differentiableAt.hasDerivAt)
  simp only[Fintype.sum_prod_type,f] at hd
  refine ⟨_,hd,?_⟩
  have h:=abs_sum_le_sum_abs (fun i=>∑x : Site 4 n,deriv (deriv (fun t=>F i x (profileField n A t))) 0) univ
  apply (h.trans (sum_le_sum (fun i _=>abs_sum_le_sum_abs _ _))).trans
  exact weighted_curvature_bound hη R hR F hlocal hgauge C hC hbound A

@[simp] lemma embedVertex_zero {n R : ℕ} (x : Site 4 n) :
    embedVertex (R:=R) x 0=x := by
  ext i
  simp[embedVertex,embedNat,Orthant.boxNat]

private lemma root_link_mem {n R : ℕ} (hR : 0<R) (x : Site 4 n) (μ : Fin 4) :
    (x,μ)∈cellLinks R x := by
  let b : Edge R:=⟨(0,μ),by simpa using hR⟩
  exact mem_image.mpr ⟨b,mem_univ b,by simp[b,cellEdge]⟩

private lemma shifted_link_mem {n R : ℕ} (hR : 0<R) (x : Site 4 n) (μ ν : Fin 4)
    (hmn : μ≠ν) : (x+step ν,μ)∈cellLinks R x := by
  let hv : ((0:Vertex R) ν).val<R:=by simpa using hR
  let v:=increment (0:Vertex R) ν hv
  have he : (v μ).val<R := by simpa only[v,increment,if_neg hmn,Pi.zero_apply,Fin.val_zero] using hR
  let b : Edge R:=⟨(v,μ),he⟩
  refine mem_image.mpr ⟨b,mem_univ b,?_⟩
  change (embedVertex x v,μ)=(x+step ν,μ)
  rw[show v=increment (0:Vertex R) ν hv from rfl,embedVertex_increment,embedVertex_zero]

lemma plaquette_support_subset {n R : ℕ} (hR : 0<R) (p : Plaquette 4 n) :
    StrongCouplingCrossing.support p⊆cellLinks R p.1 := by
  intro e he
  obtain ⟨i,_,rfl⟩:=mem_image.mp he
  fin_cases i
  · change (p.1,p.2.1.1)∈cellLinks R p.1
    exact root_link_mem hR p.1 p.2.1.1
  · change (p.1+step p.2.1.1,p.2.1.2)∈cellLinks R p.1
    exact shifted_link_mem hR p.1 p.2.1.2 p.2.1.1 (ne_of_gt p.2.2)
  · change (p.1+step p.2.1.2,p.2.1.1)∈cellLinks R p.1
    exact shifted_link_mem hR p.1 p.2.1.1 p.2.1.2 (ne_of_lt p.2.2)
  · change (p.1,p.2.1.2)∈cellLinks R p.1
    exact root_link_mem hR p.1 p.2.1.2

lemma plaquette_local {n R : ℕ} (hR : 0<R) (p : Plaquette 4 n) :
    WilsonLocalResponse.DependsOn (cellLinks R p.1) (SU2WilsonAssembly.ScaleTwo.plaquetteAction p) := by
  intro U V h
  simp only[SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply]
  apply congrArg SU2WilsonBlockIntegration.potential
  apply congrArg holonomy
  funext i
  exact h _ (plaquette_support_subset hR p (mem_image_of_mem _ (mem_univ i)))

lemma plaquette_profile {n : ℕ} (p : Plaquette 4 n) (A : Link 4 n → ℝ) (t : ℝ) :
    SU2WilsonAssembly.ScaleTwo.plaquetteAction p (profileField n A t)=
      1-Real.cos (t*WilsonMaxwellBlock.curl A p) := by
  rw[SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply,holonomy_profile]
  simp only[SU2WilsonBlockIntegration.Thermal.potential_eq,SU2WilsonCoordinates.scalar_eq_quaternion_re,
    SU2WilsonAveragedCartanJets.quaternion_cartanHom,Circle.coe_exp,Quaternion.re_coeComplex,
    Complex.exp_ofReal_mul_I_re]

lemma contDiff_plaquette_profile {n : ℕ} (p : Plaquette 4 n) (A : Link 4 n → ℝ) :
    ContDiff ℝ 2 (fun t=>SU2WilsonAssembly.ScaleTwo.plaquetteAction p (profileField n A t)) := by
  simp_rw[plaquette_profile]
  fun_prop

lemma plaquette_second {n : ℕ} (p : Plaquette 4 n) (A : Link 4 n → ℝ) :
    HasDerivAt (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.plaquetteAction p (profileField n A t)))
      ((WilsonMaxwellBlock.curl A p)^2) 0 := by
  let c:=WilsonMaxwellBlock.curl A p
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ=>1-Real.cos (t*c)) (c*Real.sin (t*c)) t := by
    convert! (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).mul_const c).cos) using 1 <;> simp only[id_eq,one_mul] <;> ring
  have he : deriv (fun t : ℝ=>1-Real.cos (t*c))=(fun t=>c*Real.sin (t*c)):=funext (fun t=>(hd t).deriv)
  simp_rw[plaquette_profile]
  change HasDerivAt (deriv (fun t : ℝ=>1-Real.cos (t*c))) (c^2) 0
  rw[he]
  simpa only[id_eq,one_mul,zero_mul,Real.cos_zero,mul_one,mul_zero,pow_two] using
    ((((hasDerivAt_id (0:ℝ)).mul_const c).sin).const_mul c)

lemma plaquette_source_bound {n : ℕ} (p : Plaquette 4 n) (A : Link 4 n → ℝ) :
    |deriv (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.plaquetteAction p (profileField n A t))) 0|≤
      16*(∑e,A e^2) := by
  rw[(plaquette_second p A).deriv,abs_of_nonneg (sq_nonneg _)]
  have hc (a b c d : ℝ) : (a+b-c-d)^2≤4*(a^2+b^2+c^2+d^2) := by
    nlinarith only[sq_nonneg (a-b),sq_nonneg (a+c),sq_nonneg (a+d),
      sq_nonneg (b+c),sq_nonneg (b+d),sq_nonneg (c-d)]
  have hm (e : Link 4 n) : A e^2≤∑i : Link 4 n,A i^2:=
    single_le_sum (fun i _=>sq_nonneg (A i)) (mem_univ e)
  have h:=hc (A (p.1,p.2.1.1)) (A (p.1+step p.2.1.1,p.2.1.2))
    (A (p.1+step p.2.1.2,p.2.1.1)) (A (p.1,p.2.1.2))
  unfold WilsonMaxwellBlock.curl WilsonMaxwellBlock.curlAt
  nlinarith only[h,hm (p.1,p.2.1.1),hm (p.1+step p.2.1.1,p.2.1.2),
    hm (p.1+step p.2.1.2,p.2.1.1),hm (p.1,p.2.1.2)]

/-- The comparison applies to the existing actual Wilson plaquette. -/
lemma wilson_plaquette_curvature_certificate {n : ℕ} (p : Plaquette 4 n) (A : Link 4 n → ℝ) :
    ∃H : ℝ,HasDerivAt (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.plaquetteAction p (profileField n A t))) H 0 ∧
      |H|≤16384*localCurvatureEnergy 1 A p.1 := by
  have h:=exists_curvature_second_response (R:=1) (by omega)
    (SU2WilsonAssembly.ScaleTwo.plaquetteAction p) p.1 (plaquette_local (by norm_num) p)
    (SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge p) (by norm_num : (0:ℝ)≤16)
    (contDiff_plaquette_profile p) (plaquette_source_bound p) A
  norm_num at h
  simpa only[SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply] using h

/-- A concrete Wilson plaquette has nonzero response on the side-three torus. -/
lemma exists_nonzero_wilson_response :
    ∃(p : Plaquette 4 0) (A : Link 4 0 → ℝ),
      HasDerivAt (deriv (fun t=>SU2WilsonAssembly.ScaleTwo.plaquetteAction p (profileField 0 A t))) 1 0 := by
  let p : Plaquette 4 0:=(0,⟨(0,1),by decide⟩)
  let A : Link 4 0 → ℝ:=Pi.single (0,0) 1
  have hs : (step (1:Fin 4):Site 4 0)≠0:=by decide
  have hc : WilsonMaxwellBlock.curl A p=1 := by
    norm_num[WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt,A,p,Pi.single_apply,hs]
  exact ⟨p,A,by simpa only[hc,one_pow] using plaquette_second p A⟩

end Mettapedia.QuantumTheory.YangMills.WilsonLocalGaugeCurvature
