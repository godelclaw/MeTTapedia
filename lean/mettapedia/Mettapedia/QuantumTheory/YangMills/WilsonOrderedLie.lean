import Mettapedia.QuantumTheory.YangMills.WilsonKernelOutputResponse

/-!
# Ordered SU(2) link derivatives of quaternion words

A word records each link, inverse link and bounded constant in its original
order. Differentiation inserts the unit imaginary generator at the actual
occurrence; inverse factors insert its conjugate on the opposite side.
Repeated differentiation retains all contacts and never commutes factors.

For a polynomial containing N words of degree at most L, every ordered
r-fold unit left-rotation derivative has norm at most N * L^r. The real
part and a scalar coefficient have the corresponding bound. Actual
HasDerivAt witnesses, continuity and support preservation accompany the
recursive response operators, including repeated links and arbitrary order.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Quaternion
namespace Mettapedia.QuantumTheory.YangMills.WilsonOrderedLie
open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonKernelOutputResponse

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

abbrev UnitBall := {q : ℍ // ‖q‖ ≤ 1}
inductive Factor (ι : Type*) where
  | const : UnitBall → Factor ι
  | link : ι → Bool → Factor ι

def factorValue {ι : Type*} (U : ι → SU2) : Factor ι → ℍ
  | .const q => q.1
  | .link i false => quaternion (U i)
  | .link i true => star (quaternion (U i))

def wordValue {ι : Type*} (U : ι → SU2) : List (Factor ι) → ℍ
  | [] => 1
  | a::w => factorValue U a * wordValue U w

def polyValue {ι : Type*} (U : ι → SU2) (p : List (List (Factor ι))) : ℍ :=
  (p.map (wordValue U)).sum

def degree {ι : Type*} : List (Factor ι) → ℕ
  | [] => 0
  | .const _ :: w => degree w
  | .link _ _ :: w => degree w + 1

def rotateLink {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (t : ℝ) (U : ι → SU2) : ι → SU2 :=
  fun i => if i=e then flow a t * U i else U i

@[simp] lemma rotateLink_zero {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (U : ι → SU2) :
    rotateLink e a 0 U=U := by funext i;simp [rotateLink]

def dFactor {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) : Factor ι → List (List (Factor ι))
  | .const _ => []
  | .link i false => if i=e then [[.const ⟨generator a, by simp [generator]⟩,.link i false]] else []
  | .link i true => if i=e then [[.link i true,.const ⟨star (generator a), by simp [generator]⟩]] else []

def dWord {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) : List (Factor ι) → List (List (Factor ι))
  | [] => []
  | f::w => ((dFactor e a f).map (fun v => v++w)) ++ ((dWord e a w).map (fun v => f::v))

def dPoly {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (p : List (List (Factor ι))) : List (List (Factor ι)) :=
  p.flatMap (dWord e a)

lemma norm_factorValue_le {ι : Type*} (U : ι → SU2) (a : Factor ι) : ‖factorValue U a‖ ≤ 1 := by
  cases a with
  | const q => exact q.2
  | link i b => cases b <;> simp [factorValue]

lemma norm_wordValue_le {ι : Type*} (U : ι → SU2) (w : List (Factor ι)) : ‖wordValue U w‖ ≤ 1 := by
  induction w with
  | nil => simp [wordValue]
  | cons a w ih =>
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_factorValue_le U a) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

lemma norm_polyValue_le {ι : Type*} (U : ι → SU2) (p : List (List (Factor ι))) :
    ‖polyValue U p‖ ≤ (p.length:ℝ) := by
  induction p with
  | nil => simp [polyValue]
  | cons w p ih =>
    simp only [polyValue,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    exact (norm_add_le _ _).trans ((add_le_add (norm_wordValue_le U w) ih).trans_eq (add_comm _ _))

@[simp] lemma wordValue_append {ι : Type*} (U : ι → SU2) (v w : List (Factor ι)) :
    wordValue U (v++w)=wordValue U v*wordValue U w := by
  induction v with
  | nil => simp [wordValue]
  | cons f v ih => simp [wordValue,ih,mul_assoc]

lemma polyValue_dWord {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (U : ι → SU2)
    (f : Factor ι) (w : List (Factor ι)) :
    polyValue U (dWord e a (f::w))=
      polyValue U (dFactor e a f)*wordValue U w+factorValue U f*polyValue U (dWord e a w) := by
  simp [dWord,polyValue,List.map_map,Function.comp_def,wordValue,List.sum_map_mul_right,List.sum_map_mul_left]

lemma hasDerivAt_quaternion_flow (a : Frame) (U : SU2) :
    HasDerivAt (fun t : ℝ => quaternion (flow a t*U)) (generator a*quaternion U) 0 := by
  simp only [quaternion_mul,quaternion_flow]
  convert! (((Real.hasDerivAt_cos 0).smul_const (1:ℍ)).add
    ((Real.hasDerivAt_sin 0).smul_const (generator a))).mul_const (quaternion U) using 1; simp

lemma hasDerivAt_factorValue {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (U : ι → SU2)
    (f : Factor ι) :
    HasDerivAt (fun t : ℝ => factorValue (rotateLink e a t U) f) (polyValue U (dFactor e a f)) 0 := by
  cases f with
  | const q => simpa [factorValue,dFactor,polyValue] using hasDerivAt_const (0:ℝ) q.1
  | link i b =>
    by_cases hi : i=e
    · subst i
      cases b with
      | false => simpa [factorValue,rotateLink,dFactor,polyValue,wordValue] using hasDerivAt_quaternion_flow a (U e)
      | true =>
        simpa [factorValue,rotateLink,dFactor,polyValue,wordValue,star_mul] using (hasDerivAt_quaternion_flow a (U e)).star
    · have hh := hasDerivAt_const (0:ℝ) (factorValue U (.link i b))
      cases b <;> simpa [factorValue,rotateLink,dFactor,polyValue,hi] using hh

lemma hasDerivAt_wordValue {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (U : ι → SU2)
    (w : List (Factor ι)) :
    HasDerivAt (fun t : ℝ => wordValue (rotateLink e a t U) w) (polyValue U (dWord e a w)) 0 := by
  induction w with
  | nil => simpa [wordValue,polyValue,dWord] using hasDerivAt_const (0:ℝ) (1:ℍ)
  | cons f w ih =>
    rw [polyValue_dWord]
    simpa only [wordValue,rotateLink_zero,Pi.mul_apply] using (hasDerivAt_factorValue e a U f).fun_mul ih

lemma hasDerivAt_polyValue {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (U : ι → SU2)
    (p : List (List (Factor ι))) :
    HasDerivAt (fun t : ℝ => polyValue (rotateLink e a t U) p) (polyValue U (dPoly e a p)) 0 := by
  induction p with
  | nil => simpa [polyValue,dPoly] using hasDerivAt_const (0:ℝ) (0:ℍ)
  | cons w p ih =>
    simpa only [polyValue,List.map_cons,List.sum_cons,dPoly,List.flatMap_cons,List.map_append,List.sum_append,Pi.add_apply] using
      (hasDerivAt_wordValue e a U w).fun_add ih

@[simp] lemma degree_append {ι : Type*} (v w : List (Factor ι)) :
    degree (v++w)=degree v+degree w := by
  induction v with
  | nil => simp [degree]
  | cons f v ih => cases f <;> simp [degree,ih,Nat.add_comm,Nat.add_left_comm]

lemma length_dWord_le {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (w : List (Factor ι)) :
    (dWord e a w).length ≤ degree w := by
  induction w with
  | nil => simp [dWord,degree]
  | cons f w ih =>
    cases f with
    | const q => simpa [dWord,dFactor,degree] using ih
    | link i b =>
      cases b <;> by_cases hi : i=e <;> simp [dWord,dFactor,degree,hi] <;> omega

lemma degree_mem_dWord {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (w v : List (Factor ι))
    (hv : v ∈ dWord e a w) : degree v=degree w := by
  induction w generalizing v with
  | nil => simp [dWord] at hv
  | cons f w ih =>
    simp only [dWord,List.mem_append,List.mem_map] at hv
    rcases hv with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · cases f with
      | const q => simp [dFactor] at hu
      | link i b =>
        cases b <;> by_cases hi : i=e <;> simp [dFactor,hi] at hu
        all_goals subst u;simp [degree]
    · have hh := ih u hu
      cases f <;> simp [degree,hh]

lemma length_dPoly_le {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame)
    (p : List (List (Factor ι))) (L : ℕ) (hp : ∀w∈p,degree w≤L) :
    (dPoly e a p).length≤p.length*L := by
  induction p with
  | nil => simp [dPoly]
  | cons w p ih =>
    have hw := (length_dWord_le e a w).trans (hp w (by simp))
    have ht := ih (fun v hv => hp v (by simp [hv]))
    simpa only [dPoly,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul] using
      (Nat.add_le_add hw ht).trans_eq (Nat.add_comm _ _)

lemma degree_mem_dPoly {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame)
    (p : List (List (Factor ι))) (L : ℕ) (hp : ∀w∈p,degree w≤L) :
    ∀w∈dPoly e a p,degree w≤L := by
  intro w hw
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp hw
  rw [degree_mem_dWord e a v w hw]
  exact hp v hv

def derived {ι : Type*} [DecidableEq ι] (p : List (List (Factor ι))) :
    List (ι × Frame) → List (List (Factor ι))
  | [] => p
  | (e,a)::rs => derived (dPoly e a p) rs

def response {ι : Type*} [DecidableEq ι] (f : (ι → SU2) → ℍ) : List (ι × Frame) → (ι → SU2) → ℍ
  | [] => f
  | (e,a)::rs => response (fun U => deriv (fun t : ℝ => f (rotateLink e a t U)) 0) rs

theorem response_polyValue {ι : Type*} [DecidableEq ι] (p : List (List (Factor ι)))
    (rs : List (ι × Frame)) : response (fun U => polyValue U p) rs = fun U => polyValue U (derived p rs) := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨e,a⟩
    simp only [response,derived]
    have he : (fun U => deriv (fun t : ℝ => polyValue (rotateLink e a t U) p) 0)=
        (fun U => polyValue U (dPoly e a p)) := by
      funext U
      exact (hasDerivAt_polyValue e a U p).deriv
    rw [he]
    exact ih _

lemma length_derived_le {ι : Type*} [DecidableEq ι] (p : List (List (Factor ι)))
    (rs : List (ι × Frame)) (L : ℕ) (hp : ∀w∈p,degree w≤L) :
    (derived p rs).length ≤ p.length*L^rs.length := by
  induction rs generalizing p with
  | nil => simp [derived]
  | cons r rs ih =>
    rcases r with ⟨e,a⟩
    apply (ih (dPoly e a p) (degree_mem_dPoly e a p L hp)).trans
    have h := Nat.mul_le_mul_right (L^rs.length) (length_dPoly_le e a p L hp)
    simpa only [List.length_cons,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem norm_response_polyValue_le {ι : Type*} [DecidableEq ι] (p : List (List (Factor ι)))
    (rs : List (ι × Frame)) (L : ℕ) (hp : ∀w∈p,degree w≤L) (U : ι → SU2) :
    ‖response (fun U => polyValue U p) rs U‖ ≤ (p.length:ℝ)*(L:ℝ)^rs.length := by
  rw [response_polyValue]
  apply (norm_polyValue_le U _).trans
  exact_mod_cast length_derived_le p rs L hp


def starFactor {ι : Type*} : Factor ι → Factor ι
  | .const q => .const ⟨star q.1, by simpa using q.2⟩
  | .link i b => .link i (!b)

def starWord {ι : Type*} (w : List (Factor ι)) : List (Factor ι) := (w.map starFactor).reverse

@[simp] lemma factorValue_star {ι : Type*} (U : ι → SU2) (f : Factor ι) :
    factorValue U (starFactor f)=star (factorValue U f) := by
  cases f with
  | const q => rfl
  | link i b => cases b <;> simp [starFactor,factorValue]

@[simp] lemma wordValue_star {ι : Type*} (U : ι → SU2) (w : List (Factor ι)) :
    wordValue U (starWord w)=star (wordValue U w) := by
  induction w with
  | nil => simp [starWord,wordValue]
  | cons f w ih => simpa [starWord,wordValue,star_mul] using congrArg (· * star (factorValue U f)) ih

@[simp] lemma degree_starWord {ι : Type*} (w : List (Factor ι)) : degree (starWord w)=degree w := by
  induction w with
  | nil => simp [starWord,degree]
  | cons f w ih =>
    simp only [starWord,List.map_cons,List.reverse_cons,degree_append] at *
    cases f <;> simp [starFactor,degree,ih]

def negPoly {ι : Type*} (p : List (List (Factor ι))) : List (List (Factor ι)) :=
  p.map (fun w => .const ⟨-1,by simp⟩::w)

def starPoly {ι : Type*} (p : List (List (Factor ι))) : List (List (Factor ι)) := p.map starWord

def mulPoly {ι : Type*} (p q : List (List (Factor ι))) : List (List (Factor ι)) :=
  p.flatMap (fun w => q.map (fun v => w++v))

@[simp] lemma polyValue_append {ι : Type*} (U : ι → SU2) (p q : List (List (Factor ι))) :
    polyValue U (p++q)=polyValue U p+polyValue U q := by simp [polyValue]

@[simp] lemma polyValue_neg {ι : Type*} (U : ι → SU2) (p : List (List (Factor ι))) :
    polyValue U (negPoly p)= -polyValue U p := by
  induction p with
  | nil => simp [polyValue,negPoly]
  | cons w p ih => simpa [polyValue,negPoly,wordValue,factorValue,add_comm] using congrArg (-wordValue U w+·) ih

@[simp] lemma polyValue_star {ι : Type*} (U : ι → SU2) (p : List (List (Factor ι))) :
    polyValue U (starPoly p)=star (polyValue U p) := by
  induction p with
  | nil => simp [polyValue,starPoly]
  | cons w p ih => simpa [polyValue,starPoly,star_add] using congrArg (star (wordValue U w)+·) ih

@[simp] lemma polyValue_mul {ι : Type*} (U : ι → SU2) (p q : List (List (Factor ι))) :
    polyValue U (mulPoly p q)=polyValue U p*polyValue U q := by
  induction p with
  | nil => simp [polyValue,mulPoly]
  | cons w p ih =>
    simp only [mulPoly,polyValue] at ih
    simp [mulPoly,polyValue,List.map_map,Function.comp_def,List.sum_map_mul_left,ih,add_mul]

@[simp] lemma length_negPoly {ι : Type*} (p : List (List (Factor ι))) : (negPoly p).length=p.length := by simp [negPoly]
@[simp] lemma length_starPoly {ι : Type*} (p : List (List (Factor ι))) : (starPoly p).length=p.length := by simp [starPoly]
@[simp] lemma length_mulPoly {ι : Type*} (p q : List (List (Factor ι))) : (mulPoly p q).length=p.length*q.length := by
  induction p with
  | nil => simp [mulPoly]
  | cons w p ih => simp [mulPoly,Nat.add_mul,Nat.add_comm]

lemma degree_negPoly {ι : Type*} {p : List (List (Factor ι))} {L : ℕ}
    (hp : ∀w∈p,degree w≤L) : ∀w∈negPoly p,degree w≤L := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact hp v hv

lemma degree_starPoly {ι : Type*} {p : List (List (Factor ι))} {L : ℕ}
    (hp : ∀w∈p,degree w≤L) : ∀w∈starPoly p,degree w≤L := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  simpa using hp v hv

lemma degree_mulPoly {ι : Type*} {p q : List (List (Factor ι))} {L M : ℕ}
    (hp : ∀w∈p,degree w≤L) (hq : ∀w∈q,degree w≤M) : ∀w∈mulPoly p q,degree w≤L+M := by
  intro w hw
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
  simpa using Nat.add_le_add (hp v hv) (hq u hu)

/-- Rotations are listed from the first derivative taken to the last. -/
def realResponse {ι : Type*} [DecidableEq ι] (f : (ι → SU2) → ℝ) : List (ι × Frame) → (ι → SU2) → ℝ
  | [] => f
  | (e,a)::rs => realResponse (fun U => deriv (fun t : ℝ => f (rotateLink e a t U)) 0) rs

theorem realResponse_polyValue {ι : Type*} [DecidableEq ι] (p : List (List (Factor ι)))
    (c : ℝ) (rs : List (ι × Frame)) :
    realResponse (fun U => c*(polyValue U p).re) rs = fun U => c*(polyValue U (derived p rs)).re := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨e,a⟩
    simp only [realResponse,derived]
    have he : (fun U => deriv (fun t : ℝ => c*(polyValue (rotateLink e a t U) p).re) 0)=
        (fun U => c*(polyValue U (dPoly e a p)).re) := by
      funext U
      exact ((realCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_polyValue e a U p)).const_mul c).deriv
    rw [he]
    exact ih _

/-- The bound counts occurrences; coincident links impose no separation premise. -/
theorem norm_realResponse_polyValue_le {ι : Type*} [DecidableEq ι] (p : List (List (Factor ι)))
    (c : ℝ) (rs : List (ι × Frame)) (L : ℕ) (hp : ∀w∈p,degree w≤L) (U : ι → SU2) :
    ‖realResponse (fun U => c*(polyValue U p).re) rs U‖ ≤ |c| *(p.length:ℝ)*(L:ℝ)^rs.length := by
  rw [realResponse_polyValue,norm_mul,Real.norm_eq_abs]
  have hr : ‖(polyValue U (derived p rs)).re‖≤‖polyValue U (derived p rs)‖ := by
    exact (realCLM.le_opNorm _).trans ((mul_le_mul_of_nonneg_right norm_realCLM_le (norm_nonneg _)).trans_eq (one_mul _))
  have hn := (norm_polyValue_le U (derived p rs)).trans
    (show ((derived p rs).length:ℝ) ≤ (p.length:ℝ)*(L:ℝ)^rs.length from by exact_mod_cast length_derived_le p rs L hp)
  exact (mul_le_mul_of_nonneg_left (hr.trans hn) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm


@[fun_prop] lemma continuous_factorValue {ι : Type*} (f : Factor ι) :
    Continuous (fun U : ι → SU2 => factorValue U f) := by
  cases f with
  | const q => exact continuous_const
  | link i b => cases b <;> dsimp [factorValue] <;> fun_prop

@[fun_prop] lemma continuous_wordValue {ι : Type*} (w : List (Factor ι)) :
    Continuous (fun U : ι → SU2 => wordValue U w) := by
  induction w with
  | nil => exact continuous_const
  | cons f w ih => exact (continuous_factorValue f).mul ih

@[fun_prop] lemma continuous_polyValue {ι : Type*} (p : List (List (Factor ι))) :
    Continuous (fun U : ι → SU2 => polyValue U p) := by
  induction p with
  | nil => exact continuous_const
  | cons w p ih => exact (continuous_wordValue w).add ih

lemma realResponse_zero {ι : Type*} [DecidableEq ι] (rs : List (ι × Frame)) :
    realResponse (fun _ : ι → SU2 => (0:ℝ)) rs = fun _ => 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa only [realResponse,deriv_const] using ih

lemma realResponse_append {ι : Type*} [DecidableEq ι] (f : (ι → SU2) → ℝ)
    (rs ts : List (ι × Frame)) : realResponse f (rs++ts)=realResponse (realResponse f rs) ts := by
  induction rs generalizing f with
  | nil => rfl
  | cons r rs ih => simpa only [List.cons_append,realResponse] using ih _

lemma hasDerivAt_realResponse_polyValue {ι : Type*} [DecidableEq ι] (p : List (List (Factor ι)))
    (c : ℝ) (rs : List (ι × Frame)) (e : ι) (a : Frame) (U : ι → SU2) :
    HasDerivAt (fun t : ℝ => realResponse (fun V => c*(polyValue V p).re) rs (rotateLink e a t U))
      (realResponse (fun V => c*(polyValue V p).re) (rs++[(e,a)]) U) 0 := by
  rw [realResponse_append]
  simp only [realResponse_polyValue,realResponse]
  exact ((realCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_polyValue e a U (derived p rs))).const_mul c).differentiableAt.hasDerivAt


lemma rotateLink_add {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame) (t u : ℝ) (U : ι → SU2) :
    rotateLink e a (t+u) U=rotateLink e a t (rotateLink e a u U) := by
  funext i
  simp only [rotateLink]
  split_ifs <;> simp only [flow_add,mul_assoc]

lemma derivative_at_rotateLink {ι : Type*} [DecidableEq ι] (e : ι) (a : Frame)
    (f g : (ι → SU2) → ℝ)
    (h0 : ∀U,HasDerivAt (fun t : ℝ => f (rotateLink e a t U)) (g U) 0)
    (U : ι → SU2) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (rotateLink e a r U)) (g (rotateLink e a t U)) t := by
  have hi : HasDerivAt (fun r : ℝ => f (rotateLink e a r (rotateLink e a t U)))
      (g (rotateLink e a t U)) (t-t) := by simpa only [sub_self] using h0 (rotateLink e a t U)
  have hh := HasDerivAt.comp (h:=fun r : ℝ => r-t) t hi
    (by simpa only [id_eq] using (hasDerivAt_id t).sub_const t)
  simpa only [Function.comp_def,←rotateLink_add,sub_add_cancel,mul_one] using hh


lemma realResponse_depends {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : (ι → SU2) → ℝ)
    (hf : ∀U V,(∀i∈S,U i=V i) → f U=f V) (rs : List (ι × Frame)) :
    ∀U V,(∀i∈S,U i=V i) → realResponse f rs U=realResponse f rs V := by
  induction rs generalizing f with
  | nil => exact hf
  | cons r rs ih =>
    rcases r with ⟨e,a⟩
    apply ih
    intro U V hUV
    apply congrArg (fun g : ℝ → ℝ => deriv g 0)
    funext t
    apply hf
    intro i hi
    simp only [rotateLink,hUV i hi]

lemma realResponse_zero_of_outside {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : (ι → SU2) → ℝ)
    (hf : ∀U V,(∀i∈S,U i=V i) → f U=f V) (rs : List (ι × Frame))
    (hout : ∃r∈rs,r.1∉S) : realResponse f rs=fun _ => 0 := by
  induction rs generalizing f with
  | nil => simp at hout
  | cons r rs ih =>
    rcases r with ⟨e,a⟩
    by_cases he : e∈S
    · have ht : ∃r∈rs,r.1∉S := by
        obtain ⟨r,hr,ho⟩ := hout
        rcases List.mem_cons.mp hr with rfl|hr
        · exact False.elim (ho he)
        · exact ⟨r,hr,ho⟩
      refine ih _ ?_ ht
      intro U V hUV
      apply congrArg (fun g : ℝ → ℝ => deriv g 0)
      funext t
      apply hf
      intro i hi
      simp only [rotateLink,hUV i hi]
    · have hz : (fun U => deriv (fun t : ℝ => f (rotateLink e a t U)) 0)=fun _ => 0 := by
        funext U
        have hh : (fun t : ℝ => f (rotateLink e a t U))=fun _ => f U := by
          funext t
          apply hf
          intro i hi
          have hie : i≠e := by intro h;subst i;exact he hi
          simp [rotateLink,hie]
        rw [hh,deriv_const]
      simp only [realResponse,hz,realResponse_zero]


end Mettapedia.QuantumTheory.YangMills.WilsonOrderedLie
