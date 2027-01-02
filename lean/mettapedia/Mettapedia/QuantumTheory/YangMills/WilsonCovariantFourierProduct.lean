/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCovariantCommutator
import Mathlib.GroupTheory.Perm.Basic

/-!
# The principal part of the covariant Wilson factor Gram

The two real factor rows and their exact counting adjoints reproduce the
sampled identity-phase Gaussian curvature coefficient, up to two explicit
operators: a curvature-sized path-order error and a periodic winding error.
Signed integer transports are never reduced modulo the torus side.

At every rate from zero to `responseRate/4`, the curvature error is bounded
by `theta * curvatureBudget`, where `curvatureBudget` is three times the
previous commutator constant. For every SU(2) field, the winding error is
bounded by `windingBudget * exp(-factorDecayRate * (n+3)/8)`. Both estimates
hold at the existing frozen spatial rate, with constants before volume,
reference index, background, spatial center and quaternion input field.
The principal blocks retain the sharper precision-kernel spatial rate.
Explicit coupling and side thresholds make the total error small.
The scalar-kernel implementation is shared by the Wilson factor and its
positive complement. Its true Grams are nonnegative; a quadratic upper
bound gives the counting-L2 operator bound with the same constant.

The principal operator is the covariantization of the sampled identity-phase
Gaussian coefficient. It is not identified here with the full charged
multiplier at an arbitrary flat holonomy, or with a current generated
Hamiltonian. Even an exactly flat field retains the explicit winding
operator. The actual kinetic/winding comparison, nonlinear remainder,
Haar and normalization contacts, current inverse and unrestricted bad-region
corrections remain separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical Quaternion InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCovariantFourierProduct
open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonCoordinates SU2WilsonBlockPilot
open WilsonCovariantEnergy WilsonCovariantCommutator
open WilsonKineticReference WilsonKineticResponse WilsonKineticLocality

/-- One actual forward link shift, with its actual backward inverse. -/
def stepEquiv {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) : Equiv.Perm (WilsonCovariantEnergy.Field n) where
  toFun := forward U μ
  invFun := backward U μ
  left_inv := backward_forward U μ
  right_inv := forward_backward U μ

lemma stepEquiv_pow {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (k : ℕ)
    (f : WilsonCovariantEnergy.Field n) :
    (stepEquiv U μ ^ k) f=word U (List.replicate k (μ,true)) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    rfl

lemma stepEquiv_inv_pow {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (k : ℕ)
    (f : WilsonCovariantEnergy.Field n) :
    ((stepEquiv U μ)⁻¹ ^ k) f=word U (List.replicate k (μ,false)) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    rfl

lemma axisWord_zpow {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (z : ℤ)
    (f : WilsonCovariantEnergy.Field n) : word U (axisWord μ z) f=(stepEquiv U μ ^ z) f := by
  cases z with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast,stepEquiv_pow]
    simp [axisWord]
  | negSucc k =>
    rw [zpow_negSucc,←inv_pow,stepEquiv_inv_pow]
    simp [axisWord,show ¬0≤Int.negSucc k by omega]

/-- Same-axis displacements add as integer powers, without reducing modulo
 the side length or setting a winding transporter to the identity. -/
lemma axisWord_add {n : ℕ} (U : Link 4 n → SU2) (μ : Fin 4) (a b : ℤ)
    (f : WilsonCovariantEnergy.Field n) :
    word U (axisWord μ (a+b)) f=word U (axisWord μ a) (word U (axisWord μ b) f) := by
  simp only [axisWord_zpow,zpow_add,Equiv.Perm.mul_apply]

lemma displacement_axisWord {n : ℕ} (μ : Fin 4) (z : ℤ) :
    displacement (n:=n) (axisWord μ z)=z • step μ := by
  cases z with
  | ofNat k =>
    simp [axisWord,displacement,offset,Int.ofNat_eq_natCast]
  | negSucc k =>
    have hz : ¬0≤Int.negSucc k := by omega
    simp only [axisWord,Int.natAbs_negSucc,hz,decide_false,displacement,List.map_replicate,
      List.sum_replicate,offset,Bool.false_eq_true,ite_false]
    simp [Int.negSucc_eq,neg_smul,add_smul,Nat.cast_smul_eq_nsmul]

/-- An unreduced ordered coordinate word in integer displacements. -/
def coordinateWords : List (Fin 4) → (Fin 4 → ℤ) → List Letter
  | [],_ => []
  | μ::ds,v => axisWord μ (v μ) ++ coordinateWords ds v

def coordinateWord (v : Fin 4 → ℤ) : List Letter := coordinateWords [0,1,2,3] v

lemma length_coordinateWords (ds : List (Fin 4)) (v : Fin 4 → ℤ) :
    (coordinateWords ds v).length=(ds.map (fun μ => (v μ).natAbs)).sum := by
  induction ds with
  | nil => rfl
  | cons μ ds ih => simp only [coordinateWords,List.length_append,length_axisWord,ih,List.map_cons,List.sum_cons]

lemma coordinateWord_connector {n : ℕ} (x y : Site 4 n) :
    coordinateWord (fun μ => (y μ-x μ).valMinAbs)=connectorWord x y := by
  simp [coordinateWord,coordinateWords,connectorWord,List.append_assoc]

lemma displacement_append {n : ℕ} (as bs : List Letter) :
    displacement (n:=n) (as++bs)=displacement as+displacement bs := by
  simp only [displacement,List.map_append,List.sum_append]

lemma displacement_coordinateWords {n : ℕ} (ds : List (Fin 4)) (v : Fin 4 → ℤ) :
    displacement (n:=n) (coordinateWords ds v)=(ds.map (fun μ => (v μ) • step μ)).sum := by
  induction ds with
  | nil => rfl
  | cons μ ds ih => rw [coordinateWords,displacement_append,displacement_axisWord,ih];rfl

/-- Merging two coordinate words only costs crossings between their axes.
 The merged displacement is still an integer vector, not its torus residue. -/
theorem coordinateWords_product {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (ds : List (Fin 4)) (u v : Fin 4 → ℤ)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (word U (coordinateWords ds u) (word U (coordinateWords ds v) f)-
      word U (coordinateWords ds (u+v)) f) ≤
      2*θ*((coordinateWords ds u).length:ℝ)*((coordinateWords ds v).length:ℝ)*countingNorm f := by
  induction ds generalizing f with
  | nil => simp [coordinateWords,word,countingNorm]
  | cons μ ds ih =>
    have he : word U (coordinateWords (μ::ds) u) (word U (coordinateWords (μ::ds) v) f)-
        word U (coordinateWords (μ::ds) (u+v)) f=
      word U (axisWord μ (u μ))
        (word U (coordinateWords ds u) (word U (axisWord μ (v μ)) (word U (coordinateWords ds v) f))-
          word U (axisWord μ (v μ)) (word U (coordinateWords ds u) (word U (coordinateWords ds v) f)))+
      word U (axisWord μ (u μ+v μ))
        (word U (coordinateWords ds u) (word U (coordinateWords ds v) f)-
          word U (coordinateWords ds (u+v)) f) := by
      simp only [coordinateWords,word_append,Pi.add_apply,axisWord_add,word_sub]
      abel
    rw [he]
    apply (countingNorm_add_le _ _).trans
    rw [countingNorm_word,countingNorm_word]
    have hc := word_word_regular U θ hθ hreg (coordinateWords ds u) (axisWord μ (v μ))
      (word U (coordinateWords ds v) f)
    rw [countingNorm_word,length_axisWord] at hc
    have hf := countingNorm_nonneg f
    calc
      _ ≤ 2*θ*((coordinateWords ds u).length:ℝ)*((v μ).natAbs:ℝ)*countingNorm f+
          2*θ*((coordinateWords ds u).length:ℝ)*((coordinateWords ds v).length:ℝ)*countingNorm f := add_le_add hc (ih f)
      _ = 2*θ*((coordinateWords ds u).length:ℝ)*
          (((v μ).natAbs:ℝ)+((coordinateWords ds v).length:ℝ))*countingNorm f := by ring
      _ ≤ 2*θ*(((u μ).natAbs:ℝ)+((coordinateWords ds u).length:ℝ))*
          (((v μ).natAbs:ℝ)+((coordinateWords ds v).length:ℝ))*countingNorm f := by
        apply mul_le_mul_of_nonneg_right _ hf
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by simp only [coordinateWords,List.length_append,length_axisWord,Nat.cast_add]

lemma shift_inverse {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f : WilsonCovariantEnergy.Field n) : shift U (a.1,!a.2) (shift U a f)=f := by
  rcases a with ⟨μ,a⟩
  cases a
  · exact forward_backward U μ f
  · exact backward_forward U μ f

lemma shift_inverse_right {n : ℕ} (U : Link 4 n → SU2) (a : Letter)
    (f : WilsonCovariantEnergy.Field n) : shift U a (shift U (a.1,!a.2) f)=f := by
  rcases a with ⟨μ,a⟩
  cases a
  · exact backward_forward U μ f
  · exact forward_backward U μ f

lemma reverseWord_cons (a : Letter) (as : List Letter) :
    reverseWord (a::as)=reverseWord as++[(a.1,!a.2)] := by simp [reverseWord]

lemma word_reverse_left {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (f : WilsonCovariantEnergy.Field n) : word U (reverseWord as) (word U as f)=f := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    rw [reverseWord_cons,word_append]
    change word U (reverseWord as) (shift U (a.1,!a.2) (shift U a (word U as f)))=f
    rw [shift_inverse,ih]

lemma word_reverse_right {n : ℕ} (U : Link 4 n → SU2) (as : List Letter)
    (f : WilsonCovariantEnergy.Field n) : word U as (word U (reverseWord as) f)=f := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih =>
    rw [reverseWord_cons,word_append,word]
    change shift U a (word U as (word U (reverseWord as) (shift U (a.1,!a.2) f)))=f
    rw [ih,shift_inverse_right]

def integerLength (v : Fin 4 → ℤ) : ℕ := ∑ μ : Fin 4,(v μ).natAbs

lemma length_coordinateWord (v : Fin 4 → ℤ) : (coordinateWord v).length=integerLength v := by
  simp [coordinateWord,length_coordinateWords,integerLength,Fin.sum_univ_four,Nat.add_assoc]

lemma integerLength_sub (u v : Fin 4 → ℤ) : integerLength (v-u)≤ integerLength u+integerLength v := by
  have h (μ : Fin 4) : (v μ-u μ).natAbs≤(u μ).natAbs+(v μ).natAbs := by
    simpa only [sub_eq_add_neg,Int.natAbs_neg,add_comm] using Int.natAbs_add_le (v μ) (-u μ)
  simpa only [integerLength,Pi.sub_apply,sum_add_distrib] using sum_le_sum (fun μ (_ : μ∈(univ : Finset (Fin 4))) => h μ)

lemma displacement_coordinateWord {n : ℕ} (v : Fin 4 → ℤ) :
    displacement (n:=n) (coordinateWord v)=(fun μ => (v μ:ZMod (n+3))) := by
  rw [coordinateWord,displacement_coordinateWords]
  funext μ
  fin_cases μ <;> simp [step,zsmul_eq_mul]

lemma offset_inverse {n : ℕ} (a : Letter) : offset (n:=n) (a.1,!a.2) = -offset a := by
  rcases a with ⟨μ,a⟩
  cases a <;> simp [offset]

lemma displacement_reverseWord {n : ℕ} (as : List Letter) :
    displacement (n:=n) (reverseWord as)= -displacement as := by
  induction as with
  | nil => simp [reverseWord,displacement]
  | cons a as ih =>
    rw [reverseWord_cons,displacement_append,ih]
    simp only [displacement,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,offset_inverse]
    abel

/-- Reordering the actual adjoint/product paths gives the unreduced
 integer coordinate displacement, with a curvature-sized error. -/
theorem coordinateWord_gram {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (u v : Fin 4 → ℤ)
    (f : WilsonCovariantEnergy.Field n) :
    countingNorm (word U (reverseWord (coordinateWord u)) (word U (coordinateWord v) f)-
      word U (coordinateWord (v-u)) f) ≤
      2*θ*(integerLength u:ℝ)*((integerLength u:ℝ)+(integerLength v:ℝ))*countingNorm f := by
  have h := coordinateWords_product U θ hθ hreg [0,1,2,3] u (v-u) f
  change countingNorm (word U (coordinateWord u) (word U (coordinateWord (v-u)) f)-
    word U (coordinateWord (u+(v-u))) f)≤
      2*θ*((coordinateWord u).length:ℝ)*((coordinateWord (v-u)).length:ℝ)*countingNorm f at h
  rw [show u+(v-u)=v by abel,length_coordinateWord,length_coordinateWord] at h
  have he : countingNorm (word U (reverseWord (coordinateWord u)) (word U (coordinateWord v) f)-
      word U (coordinateWord (v-u)) f)=
    countingNorm (word U (coordinateWord u) (word U (coordinateWord (v-u)) f)-word U (coordinateWord v) f) := by
    rw [←countingNorm_word U (coordinateWord u) _,word_sub,word_reverse_right]
    exact countingNorm_neg _ |>.symm.trans (by congr 1;abel)
  rw [he]
  apply h.trans
  have hn := countingNorm_nonneg f
  apply mul_le_mul_of_nonneg_right _ hn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast integerLength_sub u v

/-- A bound for two words with the same endpoint is pointwise. This retains
 the exact endpoint before inserting any spatial weight. -/
lemma word_difference_pointwise {n : ℕ} (U : Link 4 n → SU2) (as bs : List Letter)
    (he : displacement (n:=n) as=displacement bs) (C : ℝ)
    (h : ∀ g : WilsonCovariantEnergy.Field n,countingNorm (word U as g-word U bs g)≤C*countingNorm g)
    (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    ‖word U as f x-word U bs f x‖≤C*‖f (x+displacement as)‖ := by
  let y := x+displacement as
  let g : WilsonCovariantEnergy.Field n := Pi.single y (f y)
  have hf : f y=g y := by simp [g]
  have ha : word U as f x=word U as g x := word_congr_at U as f g x hf
  have hb : word U bs f x=word U bs g x := by
    apply word_congr_at
    rw [←he]
    exact hf
  rw [ha,hb]
  have hw := (norm_le_countingNorm (word U as g-word U bs g) x).trans (h g)
  simp only [g,countingNorm_single] at hw
  exact hw

/-- A shared endpoint turns a counting-L² estimate into a spatially
 weighted estimate with exactly the distance traveled. -/
lemma weightedNorm_endpoint_le {n : ℕ} (η : ℝ) (hη : 0≤η) (o z : Site 4 n)
    (L C : ℝ) (hC : 0≤C) (hd : ∀ x : Site 4 n,dist (x,(0:Fin 4)) (x+z,(0:Fin 4))≤L)
    (f g : WilsonCovariantEnergy.Field n) (h : ∀ x,‖g x‖≤C*‖f (x+z)‖) :
    weightedNorm η o g≤C*Real.exp (η*L)*weightedNorm η o f := by
  have hp (x : Site 4 n) : ‖spatialWeight η o x • g x‖≤
      (C*Real.exp (η*L))*‖spatialWeight η o (x+z) • f (x+z)‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (show 0<spatialWeight η o x from Real.exp_pos _),
      abs_of_pos (show 0<spatialWeight η o (x+z) from Real.exp_pos _)]
    calc
      _≤spatialWeight η o x*(C*‖f (x+z)‖) := mul_le_mul_of_nonneg_left (h x) (Real.exp_nonneg _)
      _≤(Real.exp (η*L)*spatialWeight η o (x+z))*(C*‖f (x+z)‖) :=
        mul_le_mul_of_nonneg_right (spatialWeight_ratio η hη o x (x+z) L (hd x)) (mul_nonneg hC (norm_nonneg _))
      _=_ := by ring
  have hh := countingNorm_pointwise_le (fun x => spatialWeight η o x • g x)
    (fun x => spatialWeight η o (x+z) • f (x+z)) (C*Real.exp (η*L)) (mul_nonneg hC (Real.exp_nonneg _)) hp
  rw [countingNorm_translate (fun x => spatialWeight η o x • f x) z] at hh
  exact hh

lemma word_difference_weighted {n : ℕ} (U : Link 4 n → SU2) (as bs : List Letter)
    (he : displacement (n:=n) as=displacement bs) (C : ℝ) (hC : 0≤C)
    (h : ∀ g : WilsonCovariantEnergy.Field n,countingNorm (word U as g-word U bs g)≤C*countingNorm g)
    (η : ℝ) (hη : 0≤η) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (word U as f-word U bs f)≤C*Real.exp (η*as.length)*weightedNorm η o f := by
  apply weightedNorm_endpoint_le η hη o (displacement as) as.length C hC
  · intro x
    rw [dist_comm]
    exact displacement_distance_le as x
  · intro x
    exact word_difference_pointwise U as bs he C h f x

/-- The actual ordered Gram path differs from the integer displacement
 path by a curvature error in an exponential spatial norm. -/
theorem coordinateWord_gram_weighted {n : ℕ} (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (u v : Fin 4 → ℤ)
    (η : ℝ) (hη : 0≤η) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o
      (word U (reverseWord (coordinateWord u)) (word U (coordinateWord v) f)-
        word U (coordinateWord (v-u)) f) ≤
      (2*θ*(integerLength u:ℝ)*((integerLength u:ℝ)+(integerLength v:ℝ)))*
        Real.exp (η*((integerLength u:ℝ)+(integerLength v:ℝ)))*weightedNorm η o f := by
  have he : displacement (n:=n) (reverseWord (coordinateWord u)++coordinateWord v)=
      displacement (coordinateWord (v-u)) := by
    rw [displacement_append,displacement_reverseWord,displacement_coordinateWord,
      displacement_coordinateWord,displacement_coordinateWord]
    funext μ
    simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Int.cast_sub]
    abel
  have h := word_difference_weighted U (reverseWord (coordinateWord u)++coordinateWord v)
    (coordinateWord (v-u)) he (2*θ*(integerLength u:ℝ)*((integerLength u:ℝ)+(integerLength v:ℝ)))
    (by positivity) (fun g => by simpa only [word_append] using coordinateWord_gram U θ hθ hreg u v g)
    η hη o f
  simpa only [word_append,List.length_append,length_reverseWord,length_coordinateWord,Nat.cast_add] using h


open SU2WilsonAveragedAlias SU2WilsonAveragedFourier

/-- A scalar block of the existing counting-normalized Fourier multiplier. -/
def siteKernel (n : ℕ) (a : AddChar (Site 4 n) ℂ → ℂ) (x y : Site 4 n) : ℂ :=
  (Fintype.card (Site 4 n):ℂ)⁻¹*∑ ψ,ψ x*star (ψ y)*a ψ

lemma siteKernel_synthesis (n : ℕ) (a : AddChar (Site 4 n) ℂ → ℂ) (x y : Site 4 n) :
    siteKernel n a x y=(Fintype.card (Site 4 n):ℂ)⁻¹*∑ ψ,ψ x*(star (ψ y)*a ψ) := by
  simp only [siteKernel,mul_assoc]

lemma factorKernel_siteKernel (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    factorKernel n j μ ν x y=siteKernel n (fun ψ => factorSymbol n j ψ μ ν) x y :=
  factorKernel_eq_multiplier n j μ ν x y

/-- The exact finite Fourier Gram identity retains the counting measure
 normalizer and both real components of the scalar factor. -/
theorem siteKernel_star_product (n : ℕ) (a : AddChar (Site 4 n) ℂ → ℂ) (x y : Site 4 n) :
    (∑ z : Site 4 n,star (siteKernel n a z x)*siteKernel n a z y)=
      siteKernel n (fun ψ => ((‖a ψ‖^2:ℝ):ℂ)) x y := by
  have hn : (Fintype.card (Site 4 n):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _=(Fintype.card (Site 4 n):ℂ)⁻¹*(Fintype.card (Site 4 n):ℂ)⁻¹*
      ∑ z : Site 4 n, star (∑ ψ : AddChar (Site 4 n) ℂ,ψ z*(star (ψ x)*a ψ))*
        (∑ ψ : AddChar (Site 4 n) ℂ,ψ z*(star (ψ y)*a ψ)) := by
      simp only [siteKernel_synthesis,star_mul,star_inv₀,star_natCast]
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    _=(Fintype.card (Site 4 n):ℂ)⁻¹*(Fintype.card (Site 4 n):ℂ)⁻¹*
      ((Fintype.card (Site 4 n):ℂ)*∑ ψ : AddChar (Site 4 n) ℂ,
        star (star (ψ x)*a ψ)*(star (ψ y)*a ψ)) := by rw [sum_star_synthesis]
    _=siteKernel n (fun ψ => ((‖a ψ‖^2:ℝ):ℂ)) x y := by
      have hs : (∑ ψ : AddChar (Site 4 n) ℂ,star (star (ψ x)*a ψ)*(star (ψ y)*a ψ))=
          ∑ ψ : AddChar (Site 4 n) ℂ,ψ x*star (ψ y)*((‖a ψ‖^2:ℝ):ℂ) := by
        apply sum_congr rfl
        intro ψ _
        rw [cast_norm_sq,star_mul,star_star]
        ring
      rw [hs,siteKernel]
      field_simp

lemma siteKernel_sub (n : ℕ) (a b : AddChar (Site 4 n) ℂ → ℂ) (x y : Site 4 n) :
    siteKernel n (a-b) x y=siteKernel n a x y-siteKernel n b x y := by
  simp only [siteKernel,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma char_neg_star {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (x : Site 4 n) : ψ (-x)=star (ψ x) := by
  rw [AddChar.map_neg_eq_inv]
  simp [Complex.inv_def,Complex.normSq_eq_norm_sq,AddChar.norm_apply]

lemma char_sub_star {n : ℕ} (ψ : AddChar (Site 4 n) ℂ) (x y : Site 4 n) :
    ψ (x-y)=ψ x*star (ψ y) := by rw [sub_eq_add_neg,AddChar.map_add_eq_mul,char_neg_star]

lemma siteKernel_const (n : ℕ) (c : ℂ) (x y : Site 4 n) :
    siteKernel n (fun _ => c) x y=if x=y then c else 0 := by
  have hn : (Fintype.card (Site 4 n):ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (∑ ψ : AddChar (Site 4 n) ℂ,ψ x*star (ψ y))=
      if x=y then (Fintype.card (Site 4 n):ℂ) else 0 := by
    simp_rw [←char_sub_star]
    simp only [AddChar.sum_apply_eq_ite,sub_eq_zero]
  rw [siteKernel,←sum_mul,hs]
  by_cases h : x=y
  · simp only [h,ite_true]
    rw [←mul_assoc,inv_mul_cancel₀ hn,one_mul]
  · simp only [h,ite_false,zero_mul,mul_zero]

lemma factorKernel_difference (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    factorKernel n j μ ν x y=factorKernel n j μ ν 0 (y-x) := by
  simp only [factorKernel,Pi.sub_apply,Pi.zero_apply,sub_zero]

/-- The actual identity-phase Gaussian curvature-coefficient multiplier. -/
def precisionKernel (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) : ℂ :=
  multiplier n (fun ψ => Matrix.of (fun δ ε =>
    (WilsonKineticCurvature.coefficient n (fun _ _ => 1) j ψ δ ε:ℂ))) (x,μ) (y,ν)

lemma precisionKernel_siteKernel (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    precisionKernel n j μ ν x y=siteKernel n (fun ψ =>
      (WilsonKineticCurvature.coefficient n (fun _ _ => 1) j ψ μ ν:ℂ)) x y := rfl

/-- The coefficient convolution from the two actual real Fourier rows. -/
def factorAutocorrelation (n j : ℕ) (μ ν : Fin 4) (r : Site 4 n) : ℝ :=
  ∑ z : Site 4 n,(star (factorKernel n j μ ν 0 z)*factorKernel n j μ ν 0 (z+r)).re

/-- Exact Fourier dictionary of the actual factor Gram, including its
 Wilson reserve and the counting-measure normalizer. -/
theorem factorAutocorrelation_precision (n j : ℕ) (μ ν : Fin 4) (r : Site 4 n) :
    (if r=0 then wilsonReserve else 0)+factorAutocorrelation n j μ ν r=
      (precisionKernel n j μ ν 0 r).re := by
  have hn (z : Site 4 n) :
      star (factorKernel n j μ ν (-z) 0)*factorKernel n j μ ν (-z) r=
        star (factorKernel n j μ ν 0 z)*factorKernel n j μ ν 0 (z+r) := by
    simp only [factorKernel,Pi.neg_apply,Pi.zero_apply,Pi.add_apply,sub_zero,sub_neg_eq_add,add_comm,add_zero]
  have hsum := Equiv.sum_comp (Equiv.neg (Site 4 n)) (fun z : Site 4 n =>
    star (factorKernel n j μ ν z 0)*factorKernel n j μ ν z r)
  change (∑ z : Site 4 n,star (factorKernel n j μ ν (-z) 0)*factorKernel n j μ ν (-z) r)=_ at hsum
  simp_rw [hn] at hsum
  have hg : (∑ z : Site 4 n,star (factorKernel n j μ ν 0 z)*factorKernel n j μ ν 0 (z+r))=
      siteKernel n (fun ψ => ((‖factorSymbol n j ψ μ ν‖^2:ℝ):ℂ)) 0 r := by
    rw [hsum]
    simp_rw [factorKernel_siteKernel]
    exact siteKernel_star_product n _ 0 r
  have hc : (fun ψ => ((‖factorSymbol n j ψ μ ν‖^2:ℝ):ℂ))=
      (fun ψ => (WilsonKineticCurvature.coefficient n (fun _ _ => 1) j ψ μ ν:ℂ))-
        (fun _ => (wilsonReserve:ℂ)) := by
    funext ψ
    change ((‖factorSymbol n j ψ μ ν‖^2:ℝ):ℂ)=
      (WilsonKineticCurvature.coefficient n (fun _ _ => 1) j ψ μ ν:ℂ)-(wilsonReserve:ℂ)
    rw [←Complex.ofReal_sub]
    congr 1
    linarith only [factorSymbol_norm_sq n j ψ μ ν]
  rw [hc,siteKernel_sub,siteKernel_const] at hg
  have hr := congrArg Complex.re hg
  simp only [Complex.re_sum,Complex.sub_re] at hr
  rw [←precisionKernel_siteKernel] at hr
  by_cases h : r=0
  · simp only [h,ite_true,Complex.ofReal_re] at hr ⊢
    dsimp only [factorAutocorrelation]
    linarith only [hr]
  · have hz : (0:Site 4 n)≠r := Ne.symm h
    simp only [h,hz,ite_false,Complex.zero_re,sub_zero,zero_add] at hr ⊢
    exact hr

/-- The principal kernel has the sharper precision radius rather than
 the square-root factor radius. Constants precede volume and reference index. -/
theorem precisionKernel_decay (n j : ℕ) (μ ν : Fin 4) (x y : Site 4 n) :
    ‖precisionKernel n j μ ν x y‖≤2*1107296256*Real.exp
      (-SU2WilsonAveragedGaussianAnalytic.precisionDecayRate*dist (x,(0:Fin 4)) (y,(0:Fin 4))) :=
  WilsonKineticCurvature.multiplier_coefficient_entry_exp_decay n j (fun _ _ => 1)
    (by intros;simp) (by intros;simp) (x,μ) (y,ν)

/-- The signed representatives chosen by the actual periodic connector. -/
def liftSite {n : ℕ} (z : Site 4 n) : Fin 4 → ℤ := fun μ => (z μ).valMinAbs

lemma coordinateWord_liftSite {n : ℕ} (z : Site 4 n) : coordinateWord (liftSite z)=connectorWord 0 z := by
  change coordinateWord (fun μ => (z μ).valMinAbs)=connectorWord 0 z
  simpa only [Pi.zero_apply,sub_zero] using coordinateWord_connector (0:Site 4 n) z

lemma integerLength_liftSite {n : ℕ} (z : Site 4 n) :
    integerLength (liftSite z)=connectorLength 0 z := by
  rw [←length_coordinateWord,coordinateWord_liftSite,length_connectorWord]

lemma displacement_liftSite {n : ℕ} (z : Site 4 n) :
    displacement (n:=n) (coordinateWord (liftSite z))=z := by
  rw [displacement_coordinateWord]
  funext μ
  exact ZMod.coe_valMinAbs _

/-- Wrapping is the difference between integer subtraction and the actual
 periodic representative. It is independent of whether the field is flat. -/
def Wraps {n : ℕ} (z w : Site 4 n) : Prop := liftSite w-liftSite z≠liftSite (w-z)

lemma liftSite_component_bound {n : ℕ} (z : Site 4 n) (μ : Fin 4) :
    |(liftSite z μ:ℝ)|≤dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)) := by
  have h := dist_le_pi_dist (position ((0:Site 4 n),(0:Fin 4))) (position (z,(0:Fin 4))) μ
  rw [coordinate_distance] at h
  have he : |((z μ).valMinAbs:ℝ)|=((z μ).valMinAbs.natAbs:ℝ) := by
    rw [←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  simpa only [liftSite,he,Pi.zero_apply,sub_zero,dist_link_eq] using h

/-- A winding mismatch can only occur in the spatial tail of the factor
 coefficients. This includes the even-side endpoint convention. -/
theorem wraps_distance {n : ℕ} (z w : Site 4 n) (h : Wraps z w) :
    (n+3:ℝ)/2≤dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+
      dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)) := by
  by_contra hn
  have hs : dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+
      dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4))<(n+3:ℝ)/2 := lt_of_not_ge hn
  apply h
  funext μ
  have ha : |((liftSite w μ-liftSite z μ:ℤ):ℝ)|<(n+3:ℝ)/2 := by
    rw [Int.cast_sub]
    exact ((abs_sub _ _).trans (add_le_add (liftSite_component_bound w μ) (liftSite_component_bound z μ))).trans_lt
      (by simpa only [add_comm] using hs)
  have hc : (w-z) μ=((liftSite w μ-liftSite z μ:ℤ):ZMod (n+3)) := by
    simp only [Int.cast_sub,liftSite,ZMod.coe_valMinAbs,Pi.sub_apply]
  have hb : (liftSite w μ-liftSite z μ)*2∈Set.Ioc (-((n+3:ℕ):ℤ)) ((n+3:ℕ):ℤ) := by
    constructor
    · have hh : -((n+3:ℕ):ℝ)<((liftSite w μ-liftSite z μ:ℤ):ℝ)*2 := by
        have hz := (abs_lt.mp ha).1
        push_cast at hz ⊢
        linarith only [hz]
      exact_mod_cast hh
    · have hh : ((liftSite w μ-liftSite z μ:ℤ):ℝ)*2≤((n+3:ℕ):ℝ) := by
        have hz := (abs_lt.mp ha).2
        push_cast at hz ⊢
        linarith only [hz]
      exact_mod_cast hh
  exact ((ZMod.valMinAbs_spec ((w-z) μ) (liftSite w μ-liftSite z μ)).mpr ⟨hc,hb⟩).symm

/-- The actual winding path defect. It is not declared curvature-sized. -/
def windingPair {n : ℕ} (U : Link 4 n → SU2) (z w : Site 4 n)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  word U (coordinateWord (liftSite w-liftSite z)) f-word U (connectorWord 0 (w-z)) f

lemma windingPair_zero {n : ℕ} (U : Link 4 n → SU2) (z w : Site 4 n)
    (h : ¬Wraps z w) (f : WilsonCovariantEnergy.Field n) : windingPair U z w f=0 := by
  have he : liftSite w-liftSite z=liftSite (w-z) := not_not.mp h
  simp only [windingPair,he,coordinateWord_liftSite,sub_self]

lemma word_difference_counting_le {n : ℕ} (U : Link 4 n → SU2) (as bs : List Letter)
    (f : WilsonCovariantEnergy.Field n) : countingNorm (word U as f-word U bs f)≤2*countingNorm f := by
  rw [sub_eq_add_neg]
  exact (countingNorm_add_le _ _).trans_eq (by rw [countingNorm_word,countingNorm_neg,countingNorm_word];ring)

lemma windingPair_weighted {n : ℕ} (U : Link 4 n → SU2) (z w : Site 4 n)
    (η : ℝ) (hη : 0≤η) (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (windingPair U z w f)≤
      2*Real.exp (η*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ)))*weightedNorm η o f := by
  have he : displacement (n:=n) (coordinateWord (liftSite w-liftSite z))=
      displacement (connectorWord 0 (w-z)) := by
    rw [←coordinateWord_liftSite,displacement_liftSite,displacement_coordinateWord]
    funext μ
    simp only [Pi.sub_apply,Int.cast_sub,liftSite,ZMod.coe_valMinAbs]
  have h := word_difference_weighted U (coordinateWord (liftSite w-liftSite z))
    (connectorWord 0 (w-z)) he 2 (by norm_num) (word_difference_counting_le U _ _) η hη o f
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (weightedNorm_nonneg η o f)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hη
  rw [length_coordinateWord]
  have hh := integerLength_sub (liftSite z) (liftSite w)
  rw [integerLength_liftSite,integerLength_liftSite] at hh
  exact_mod_cast hh

lemma weightedNorm_zero_field {n : ℕ} (η : ℝ) (o : Site 4 n) :
    weightedNorm η o (0:WilsonCovariantEnergy.Field n)=0 := by
  have he : (fun x => spatialWeight η o x • (0:WilsonCovariantEnergy.Field n) x)=0 := by
    funext x;simp
  change countingNorm (fun x => spatialWeight η o x • (0:WilsonCovariantEnergy.Field n) x)=0
  rw [he]
  exact norm_zero

/-- Curvature reordering is paid by second and first connector moments. -/
def curvatureBudget : ℝ := (responseBudget 2*responseBudget 0+(responseBudget 1)^2)/2

/-- The normalized curvature remainder uses three times the preceding
 commutator constant, with no dependence on volume or reference index. -/
lemma curvatureBudget_eq : curvatureBudget=3*WilsonCovariantCommutator.commutatorBudget := by
  unfold curvatureBudget WilsonCovariantCommutator.commutatorBudget responseBudget responseOrder
  norm_num only [Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,pow_zero,pow_one]
  have hn : factorDecayRate≠0 := factorDecayRate_pos.ne'
  field_simp
  ring

lemma curvatureBudget_pos : 0<curvatureBudget := by
  rw [curvatureBudget_eq]
  exact mul_pos (by norm_num) commutatorBudget_pos

/-- Uniform winding budget fixed before volume, reference index or field. -/
def windingBudget : ℝ := 2*80000^2*(exponentialVolumeBound 4 (factorDecayRate/2))^2

lemma windingBudget_pos : 0<windingBudget := by
  have h : Real.exp (-(factorDecayRate/2/(4:ℝ)))<1 :=
    Real.exp_lt_one_iff.mpr (by have h:=factorDecayRate_pos;linarith)
  have hd : 0<1-Real.exp (-(factorDecayRate/2/(4:ℝ))) := sub_pos.mpr h
  unfold windingBudget exponentialVolumeBound
  push_cast
  exact mul_pos (by norm_num)
    (pow_pos (mul_pos (by norm_num) (pow_pos (mul_pos (by norm_num) (inv_pos.mpr hd)) _)) _)

/-! ## Scalar kernel Grams and their localized path errors -/

def realCoefficient {n : ℕ} (k : Site 4 n → ℂ) (b : Bool) (z : Site 4 n) : ℝ :=
  if b then (k z).im else (k z).re

def kernelFilter {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (b : Bool) (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  WilsonCovariantCommutator.filter U univ (realCoefficient k b) (connectorWord 0) f

def kernelAdjoint {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (b : Bool) (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  WilsonCovariantCommutator.filter U univ (realCoefficient k b) (fun z=>reverseWord (connectorWord 0 z)) f

def kernelGram {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  kernelAdjoint k U false (kernelFilter k U false f)+kernelAdjoint k U true (kernelFilter k U true f)

lemma kernelGram_pairing {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f g : WilsonCovariantEnergy.Field n) :
    pairing f (kernelGram k U g)=
      pairing (kernelFilter k U false f) (kernelFilter k U false g)+
        pairing (kernelFilter k U true f) (kernelFilter k U true g) := by
  rw [kernelGram,pairing_add_right]
  exact congrArg₂ (fun a b : ℝ=>a+b)
    (pairing_filter U univ (realCoefficient k false) (connectorWord 0) f (kernelFilter k U false g)).symm
    (pairing_filter U univ (realCoefficient k true) (connectorWord 0) f (kernelFilter k U true g)).symm

lemma kernelGram_nonneg {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) : 0≤pairing f (kernelGram k U f) := by
  rw [kernelGram_pairing,pairing_self,pairing_self]
  exact add_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (sum_nonneg (fun _ _=>sq_nonneg _))

def kernelPair {n : ℕ} (k : Site 4 n → ℂ) (z w : Site 4 n) : ℝ := (star (k z)*k w).re

lemma kernelPair_components {n : ℕ} (k : Site 4 n → ℂ) (z w : Site 4 n) :
    kernelPair k z w=realCoefficient k false z*realCoefficient k false w+
      realCoefficient k true z*realCoefficient k true w := by
  simp only [kernelPair,realCoefficient,Bool.false_eq_true,ite_false,ite_true,
    Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

lemma kernelPair_norm_le {n : ℕ} (k : Site 4 n → ℂ) (z w : Site 4 n) :
    |kernelPair k z w|≤‖k z‖*‖k w‖ :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,norm_star])

lemma kernelGram_pairs {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) :
    kernelGram k U f=∑ z : Site 4 n,∑ w : Site 4 n,
      kernelPair k z w • word U (reverseWord (connectorWord 0 z)) (word U (connectorWord 0 w) f) := by
  have hb (b : Bool) : kernelAdjoint k U b (kernelFilter k U b f)=
      ∑ z : Site 4 n,∑ w : Site 4 n,
        (realCoefficient k b z*realCoefficient k b w) •
          word U (reverseWord (connectorWord 0 z)) (word U (connectorWord 0 w) f) := by
    simp only [kernelAdjoint,kernelFilter,WilsonCovariantCommutator.filter,word_sum,word_smul,smul_sum,smul_smul]
  rw [kernelGram,hb,hb,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  rw [←add_smul,kernelPair_components]

def kernelMoment {n : ℕ} (g : Site 4 n → ℂ) (η : ℝ) (k : ℕ) : ℝ :=
  ∑ z : Site 4 n,‖g z‖*(connectorLength 0 z:ℝ)^k*Real.exp (η*(connectorLength 0 z:ℝ))

lemma kernelMoment_nonneg {n : ℕ} (g : Site 4 n → ℂ) (η : ℝ) (k : ℕ) : 0≤kernelMoment g η k := by
  apply sum_nonneg;intro z _;positivity

private lemma sum_pair_moment {ι : Type*} [Fintype ι] (a l : ι → ℝ) :
    (∑ z : ι,∑ w : ι,a z*a w*l z*(l z+l w))=
      (∑ z : ι,a z*(l z)^2)*(∑ w : ι,a w)+(∑ z : ι,a z*l z)*(∑ w : ι,a w*l w) := by
  rw [sum_mul_sum,sum_mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  ring

private lemma pair_kernelMoment {n : ℕ} (g : Site 4 n → ℂ) (η : ℝ) :
    (∑ z : Site 4 n,∑ w : Site 4 n,
      (‖g z‖*Real.exp (η*(connectorLength 0 z:ℝ)))*
      (‖g w‖*Real.exp (η*(connectorLength 0 w:ℝ)))*
      (connectorLength 0 z:ℝ)*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ)))=
      kernelMoment g η 2*kernelMoment g η 0+(kernelMoment g η 1)^2 := by
  rw [sum_pair_moment]
  have he (k : ℕ) : (∑ z : Site 4 n,
      (‖g z‖*Real.exp (η*(connectorLength 0 z:ℝ)))*(connectorLength 0 z:ℝ)^k)=
      kernelMoment g η k := by
    apply sum_congr rfl
    intro z _
    ring
  have h0 := he 0
  have h1 := he 1
  simp only [pow_zero,mul_one,pow_one] at h0 h1
  rw [he 2,h0,h1]
  ring

/-- The actual pathwise curvature remainder, before replacing an integer
 displacement by its periodic representative. -/
def kernelCurvature {n : ℕ} (g : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑ z : Site 4 n,∑ w : Site 4 n,kernelPair g z w •
    (word U (reverseWord (connectorWord 0 z)) (word U (connectorWord 0 w) f)-
      word U (coordinateWord (liftSite w-liftSite z)) f)

/-- Spatially weighted curvature error of the actual two-row Gram operator.
 The bound uses polynomial connector moments and is uniform in volume. -/
theorem kernelCurvature_moments {n : ℕ} (g : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (kernelCurvature g U f)≤
      2*θ*(kernelMoment g η 2*kernelMoment g η 0+(kernelMoment g η 1)^2)*weightedNorm η o f := by
  have hf := weightedNorm_nonneg η o f
  have ht : weightedNorm η o (kernelCurvature g U f)≤
      ∑ z : Site 4 n,∑ w : Site 4 n,|kernelPair g z w| *weightedNorm η o
        (word U (reverseWord (connectorWord 0 z)) (word U (connectorWord 0 w) f)-
          word U (coordinateWord (liftSite w-liftSite z)) f) := by
    apply (weightedNorm_sum_le η o univ _).trans
    apply sum_le_sum
    intro z _
    exact (weightedNorm_sum_le η o univ _).trans_eq (by simp only [weightedNorm_smul])
  apply ht.trans
  calc
    _ ≤ ∑ z : Site 4 n,∑ w : Site 4 n,
        (‖g z‖*‖g w‖)*
        ((2*θ*(connectorLength 0 z:ℝ)*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ)))*
          Real.exp (η*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ))))*weightedNorm η o f := by
      apply sum_le_sum;intro z _
      apply sum_le_sum;intro w _
      have hc := coordinateWord_gram_weighted U θ hθ hreg (liftSite z) (liftSite w) η hη o f
      simp only [coordinateWord_liftSite,integerLength_liftSite] at hc
      exact (mul_le_mul (kernelPair_norm_le g z w) hc (weightedNorm_nonneg η o _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ = 2*θ*(∑ z : Site 4 n,∑ w : Site 4 n,
        (‖g z‖*Real.exp (η*(connectorLength 0 z:ℝ)))*
        (‖g w‖*Real.exp (η*(connectorLength 0 w:ℝ)))*
        (connectorLength 0 z:ℝ)*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ)))*weightedNorm η o f := by
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl;intro z _
      apply sum_congr rfl;intro w _
      rw [mul_add η (connectorLength 0 z:ℝ) (connectorLength 0 w:ℝ),Real.exp_add]
      ring
    _ = _ := by rw [pair_kernelMoment]

def kernelWinding {n : ℕ} (g : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑ z : Site 4 n,∑ w : Site 4 n,kernelPair g z w • windingPair U z w f

def kernelWrapped {n : ℕ} (g : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑ z : Site 4 n,∑ w : Site 4 n,kernelPair g z w • word U (connectorWord 0 (w-z)) f

lemma kernelGram_decomposition {n : ℕ} (g : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) :
    kernelGram g U f=kernelWrapped g U f+kernelWinding g U f+kernelCurvature g U f := by
  rw [kernelGram_pairs]
  simp only [kernelWrapped,kernelWinding,windingPair,kernelCurvature,smul_sub,sum_sub_distrib]
  abel

lemma kernel_connector_budget {n : ℕ} (g : Site 4 n → ℂ)
    (hdecay : ∀ y,‖g y‖≤80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) (k : ℕ) :
    (∑ y : Site 4 n, Real.exp (responseRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))*
      ‖g y‖*(2*(connectorLength (0:Site 4 n) y:ℝ)+4)^k) ≤ responseBudget k/2 := by
  have hp (y : Site 4 n) :
      Real.exp (responseRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))*
        ‖g y‖*(2*(connectorLength (0:Site 4 n) y:ℝ)+4)^k ≤
      (80000*Real.exp (factorDecayRate/8)*responseOrder k)*
        Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4))) := by
    calc
      _ ≤ Real.exp ((factorDecayRate/4)*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))*
          (80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4))))*
          (responseOrder k*Real.exp (factorDecayRate/8)*
            Real.exp ((factorDecayRate/4)*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hdecay y) (Real.exp_nonneg _))
          (connector_power_le (0:Site 4 n) y k) (by positivity) (by positivity)
      _ = (80000*Real.exp (factorDecayRate/8)*responseOrder k)*
          (Real.exp ((factorDecayRate/4)*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))*
            Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))*
              Real.exp ((factorDecayRate/4)*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) := by ring
      _ = _ := by
        rw [←Real.exp_add, ←Real.exp_add]
        congr 2
        ring
  have hs : (∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) ≤
      exponentialVolumeBound 4 (factorDecayRate/2) := by
    have h : (∑ y : Site 4 n, Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) ≤
        ∑ e : Link 4 n, Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) e) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum (fun y _ => single_le_sum (fun _ _ => Real.exp_nonneg _) (mem_univ (0:Fin 4)))
    exact h.trans (sum_exp_dist_le (by decide) (by have h:=factorDecayRate_pos; positivity) ((0:Site 4 n),(0:Fin 4)))
  calc
    _ ≤ ∑ y : Site 4 n, (80000*Real.exp (factorDecayRate/8)*responseOrder k)*
        Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4))) :=
      Finset.sum_le_sum (fun y _ => hp y)
    _ ≤ (80000*Real.exp (factorDecayRate/8)*responseOrder k)*
        exponentialVolumeBound 4 (factorDecayRate/2) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (by have h:=responseOrder_pos k; positivity)
    _ = responseBudget k/2 := by unfold responseBudget; ring

lemma kernelMoment_le {n : ℕ} (g : Site 4 n → ℂ)
    (hdecay : ∀ y,‖g y‖≤80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4)
    (k : ℕ) : kernelMoment g η k≤responseBudget k/2 := by
  have hp (z : Site 4 n) :
      ‖g z‖*(connectorLength 0 z:ℝ)^k*Real.exp (η*(connectorLength 0 z:ℝ)) ≤
      Real.exp (responseRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))*
        ‖g z‖*(2*(connectorLength 0 z:ℝ)+4)^k := by
    have he : η*(connectorLength 0 z:ℝ)≤responseRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)) := by
      have hl := mul_le_mul_of_nonneg_left (connectorLength_le (0:Site 4 n) z) hη
      have hr := mul_le_mul_of_nonneg_right hη' (dist_nonneg : 0≤dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))
      nlinarith only [hl,hr]
    have hL : (connectorLength (0:Site 4 n) z:ℝ)≤2*(connectorLength 0 z:ℝ)+4 := by
      have h := Nat.cast_nonneg (α:=ℝ) (connectorLength (0:Site 4 n) z);linarith only [h]
    calc
      _ ≤ (‖g z‖*(2*(connectorLength 0 z:ℝ)+4)^k)*
          Real.exp (responseRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL k) (norm_nonneg _))
          (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  exact (sum_le_sum (fun z _ => hp z)).trans (kernel_connector_budget g hdecay k)

theorem kernelCurvature_weighted {n : ℕ} (g : Site 4 n → ℂ)
    (hdecay : ∀ y,‖g y‖≤80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4)
    (o : Site 4 n) (U : Link 4 n → SU2)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (kernelCurvature g U f)≤θ*curvatureBudget*weightedNorm η o f := by
  apply (kernelCurvature_moments g U θ hθ hreg η hη o f).trans
  apply mul_le_mul_of_nonneg_right _ (weightedNorm_nonneg η o f)
  have hprod : kernelMoment g η 2*kernelMoment g η 0≤(responseBudget 2/2)*(responseBudget 0/2) :=
    mul_le_mul (kernelMoment_le g hdecay η hη hη' 2) (kernelMoment_le g hdecay η hη hη' 0)
      (kernelMoment_nonneg g η 0)
      ((kernelMoment_nonneg g η 2).trans (kernelMoment_le g hdecay η hη hη' 2))
  have hsquare : (kernelMoment g η 1)^2≤(responseBudget 1/2)^2 :=
    (sq_le_sq₀ (kernelMoment_nonneg g η 1)
      ((kernelMoment_nonneg g η 1).trans (kernelMoment_le g hdecay η hη hη' 1))).mpr
        (kernelMoment_le g hdecay η hη hη' 1)
  have hh := mul_le_mul_of_nonneg_left (add_le_add hprod hsquare) (mul_nonneg (show (0:ℝ)≤2 by norm_num) hθ)
  exact hh.trans_eq (by unfold curvatureBudget;ring)

lemma kernelWindingPair_tail {n : ℕ} (g : Site 4 n → ℂ)
    (hdecay : ∀ y,‖g y‖≤80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) (U : Link 4 n → SU2)
    (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4) (o : Site 4 n) (z w : Site 4 n)
    (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (kernelPair g z w • windingPair U z w f)≤
      (2*80000^2*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*
        Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))*
        Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))*weightedNorm η o f := by
  by_cases h : Wraps z w
  · rw [weightedNorm_smul]
    have hc := kernelPair_norm_le g z w
    have hz := hdecay z
    have hw := hdecay w
    have hp := windingPair_weighted U z w η hη o f
    have hcoef : |kernelPair g z w|≤
        (80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))))*
        (80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))) :=
      hc.trans (mul_le_mul hz hw (norm_nonneg _) (by positivity))
    have hexp : -factorDecayRate*(dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+
        dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))+
        η*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ))≤
      -factorDecayRate*(n+3:ℝ)/8-(factorDecayRate/2)*
        (dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+
          dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4))) := by
      have hL := mul_le_mul_of_nonneg_left
        (add_le_add (connectorLength_le (0:Site 4 n) z) (connectorLength_le (0:Site 4 n) w)) hη
      have hηg : η≤factorDecayRate/16 := by dsimp only [responseRate] at hη';linarith only [hη']
      have hr := mul_le_mul_of_nonneg_right hηg
        (add_nonneg (dist_nonneg : 0≤dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))
          (dist_nonneg : 0≤dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4))))
      have hl := mul_le_mul_of_nonneg_left (wraps_distance z w h) factorDecayRate_pos.le
      nlinarith only [hL,hr,hl]
    calc
      _≤((80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))))*
          (80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))))*
          (2*Real.exp (η*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ)))*weightedNorm η o f) :=
        mul_le_mul hcoef hp (weightedNorm_nonneg η o _) (by positivity)
      _=(2*80000^2*Real.exp (-factorDecayRate*
          (dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))+
          η*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ))))*weightedNorm η o f := by
        rw [show -factorDecayRate*(dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+
            dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))+
            η*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ))=
          -factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+
          -factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4))+
          η*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ)) by ring,
          Real.exp_add,Real.exp_add]
        ring
      _≤(2*80000^2*Real.exp (-factorDecayRate*(n+3:ℝ)/8-(factorDecayRate/2)*
          (dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))))*weightedNorm η o f :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num))
          (weightedNorm_nonneg η o f)
      _=_ := by
        rw [show -factorDecayRate*(n+3:ℝ)/8-(factorDecayRate/2)*
            (dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))+dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))=
          -factorDecayRate*(n+3:ℝ)/8+
            (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))+
            (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4))) by ring,
          Real.exp_add,Real.exp_add]
        ring
  · rw [windingPair_zero U z w h,smul_zero,weightedNorm_zero_field]
    positivity [weightedNorm_nonneg η o f]

theorem kernelWinding_weighted {n : ℕ} (g : Site 4 n → ℂ)
    (hdecay : ∀ y,‖g y‖≤80000*Real.exp (-factorDecayRate*dist ((0:Site 4 n),(0:Fin 4)) (y,(0:Fin 4)))) (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4)
    (o : Site 4 n) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (kernelWinding g U f)≤
      windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8)*weightedNorm η o f := by
  have hf := weightedNorm_nonneg η o f
  have hs := WilsonGaussianSourceLocality.site_exp_count n (half_pos factorDecayRate_pos) (0:Site 4 n)
  have ht : weightedNorm η o (kernelWinding g U f)≤
      ∑ z : Site 4 n,∑ w : Site 4 n,
        (2*80000^2*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*
          Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))*
          Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))*weightedNorm η o f := by
    apply (weightedNorm_sum_le η o univ _).trans
    apply sum_le_sum;intro z _
    apply (weightedNorm_sum_le η o univ _).trans
    exact sum_le_sum (fun w _ => kernelWindingPair_tail g hdecay U η hη hη' o z w f)
  apply ht.trans
  calc
    _=(2*80000^2*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*
        (∑ z : Site 4 n,Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4))))^2*weightedNorm η o f := by
      rw [pow_two (∑ z : Site 4 n,Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))),sum_mul_sum]
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl;intro z _
      apply sum_congr rfl;intro w _
      ring
    _≤(2*80000^2*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*
        (exponentialVolumeBound 4 (factorDecayRate/2))^2*weightedNorm η o f := by
      apply mul_le_mul_of_nonneg_right _ hf
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sq_le_sq₀ (sum_nonneg (fun _ _ => Real.exp_nonneg _))
        ((sum_nonneg (fun _ _ => Real.exp_nonneg _)).trans hs)).mpr hs
    _=_ := by unfold windingBudget;ring

def kernelAutocorrelation {n : ℕ} (g : Site 4 n → ℂ) (r : Site 4 n) : ℝ :=
  ∑ z : Site 4 n,(star (g z)*g (z+r)).re

lemma kernelWrapped_autocorrelation {n : ℕ} (g : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f : WilsonCovariantEnergy.Field n) :
    kernelWrapped g U f=∑ r : Site 4 n,kernelAutocorrelation g r • word U (connectorWord 0 r) f := by
  calc
    _=∑ z : Site 4 n,∑ r : Site 4 n,kernelPair g z (z+r) • word U (connectorWord 0 r) f := by
      apply sum_congr rfl
      intro z _
      have h := Equiv.sum_comp (Equiv.addLeft z) (fun w : Site 4 n=>
        kernelPair g z w • word U (connectorWord 0 (w-z)) f)
      simpa only [Equiv.coe_addLeft,add_sub_cancel_left] using h.symm
    _=_ := by
      rw [sum_comm]
      simp only [kernelAutocorrelation,kernelPair,sum_smul]

lemma siteKernel_difference (n : ℕ) (a : AddChar (Site 4 n) ℂ → ℂ) (x y : Site 4 n) :
    siteKernel n a x y=siteKernel n a 0 (y-x) := by
  simp only [siteKernel,AddChar.map_zero_eq_one,one_mul,char_sub_star,star_mul,star_star]

lemma kernelAutocorrelation_siteKernel (n : ℕ) (a : AddChar (Site 4 n) ℂ → ℂ) (r : Site 4 n) :
    kernelAutocorrelation (fun z=>siteKernel n a 0 z) r=
      (siteKernel n (fun ψ=>((‖a ψ‖^2:ℝ):ℂ)) 0 r).re := by
  have hn (z : Site 4 n) :
      star (siteKernel n a (-z) 0)*siteKernel n a (-z) r=
        star (siteKernel n a 0 z)*siteKernel n a 0 (z+r) := by
    rw [siteKernel_difference n a (-z) 0,siteKernel_difference n a (-z) r]
    simp only [sub_neg_eq_add,add_zero,add_comm]
  have hsum := Equiv.sum_comp (Equiv.neg (Site 4 n)) (fun z : Site 4 n=>
    star (siteKernel n a z 0)*siteKernel n a z r)
  change (∑ z : Site 4 n,star (siteKernel n a (-z) 0)*siteKernel n a (-z) r)=_ at hsum
  simp_rw [hn] at hsum
  have hg : (∑ z : Site 4 n,star (siteKernel n a 0 z)*siteKernel n a 0 (z+r))=
      siteKernel n (fun ψ=>((‖a ψ‖^2:ℝ):ℂ)) 0 r := by
    rw [hsum]
    exact siteKernel_star_product n a 0 r
  simpa only [kernelAutocorrelation,Complex.re_sum] using congrArg Complex.re hg

lemma pairing_countingNorm_le {n : ℕ} (f g : WilsonCovariantEnergy.Field n) :
    |pairing f g|≤countingNorm f*countingNorm g := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 f : PiLp 2 (fun _ : Site 4 n=>ℍ)) (WithLp.toLp 2 g)
  simpa only [countingNorm,pairing,PiLp.inner_apply] using h

lemma kernelGram_symmetric {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f g : WilsonCovariantEnergy.Field n) : pairing f (kernelGram k U g)=pairing (kernelGram k U f) g := by
  rw [pairing_comm (kernelGram k U f) g,kernelGram_pairing,kernelGram_pairing]
  exact congrArg₂ (fun a b : ℝ=>a+b) (pairing_comm _ _) (pairing_comm _ _)

lemma kernelGram_cauchy {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (f g : WilsonCovariantEnergy.Field n) :
    (pairing f (kernelGram k U g))^2≤
      pairing f (kernelGram k U f)*pairing g (kernelGram k U g) := by
  have h0 := pairing_countingNorm_le (kernelFilter k U false f) (kernelFilter k U false g)
  have h1 := pairing_countingNorm_le (kernelFilter k U true f) (kernelFilter k U true g)
  have hsum : |pairing f (kernelGram k U g)|≤
      countingNorm (kernelFilter k U false f)*countingNorm (kernelFilter k U false g)+
        countingNorm (kernelFilter k U true f)*countingNorm (kernelFilter k U true g) := by
    rw [kernelGram_pairing]
    exact (abs_add_le _ _).trans (add_le_add h0 h1)
  have hsq := (sq_le_sq₀ (abs_nonneg _) (add_nonneg
    (mul_nonneg (countingNorm_nonneg _) (countingNorm_nonneg _))
    (mul_nonneg (countingNorm_nonneg _) (countingNorm_nonneg _)))).mpr hsum
  rw [sq_abs] at hsq
  rw [kernelGram_pairing k U f f,kernelGram_pairing k U g g,
    pairing_self,pairing_self,pairing_self,pairing_self]
  rw [←countingNorm_sq,←countingNorm_sq,←countingNorm_sq,←countingNorm_sq]
  nlinarith only [hsq,sq_nonneg
    (countingNorm (kernelFilter k U false f)*countingNorm (kernelFilter k U true g)-
      countingNorm (kernelFilter k U true f)*countingNorm (kernelFilter k U false g))]

/-- A quadratic bound of a true two-row Gram gives its counting-L2 norm
 bound with the same constant, without a simultaneous spectral basis. -/
theorem kernelGram_norm_le_of_quadratic {n : ℕ} (k : Site 4 n → ℂ) (U : Link 4 n → SU2)
    (M : ℝ) (hM : 0≤M)
    (hupper : ∀ f : WilsonCovariantEnergy.Field n,pairing f (kernelGram k U f)≤M*energy f)
    (f : WilsonCovariantEnergy.Field n) : countingNorm (kernelGram k U f)≤M*countingNorm f := by
  let g := kernelGram k U f
  have hg0 : 0≤energy g := sum_nonneg (fun _ _=>sq_nonneg _)
  have hquad : (energy g)^2≤(M^2*energy f)*energy g := by
    have h := kernelGram_cauchy k U f g
    have he : pairing f (kernelGram k U g)=energy g := by
      rw [kernelGram_symmetric]
      exact pairing_self g
    rw [he] at h
    have hp := mul_le_mul (hupper f) (hupper g) (kernelGram_nonneg k U g)
      (mul_nonneg hM (show 0≤energy f from sum_nonneg (fun _ _=>sq_nonneg _)))
    exact h.trans (hp.trans_eq (by ring))
  have henergy : energy g≤M^2*energy f := by
    by_cases hz : energy g=0
    · rw [hz]
      exact mul_nonneg (sq_nonneg M) (sum_nonneg (fun _ _=>sq_nonneg _))
    · have hp : 0<energy g := lt_of_le_of_ne hg0 (Ne.symm hz)
      exact (mul_le_mul_iff_left₀ hp).mp (by simpa only [pow_two,mul_comm (energy g)] using hquad)
  apply (sq_le_sq₀ (countingNorm_nonneg _) (mul_nonneg hM (countingNorm_nonneg _))).mp
  rw [countingNorm_sq,mul_pow,countingNorm_sq]
  exact henergy

/-! ## The actual Wilson Fourier factor -/

/-- Polynomial connector moments retain the same pre-existing coefficient
 budget at every admissible spatial weight. -/
def lengthMoment (n j : ℕ) (μ ν : Fin 4) (η : ℝ) (k : ℕ) : ℝ :=
  kernelMoment (fun z=>factorKernel n j μ ν 0 z) η k

lemma lengthMoment_nonneg (n j : ℕ) (μ ν : Fin 4) (η : ℝ) (k : ℕ) :
    0≤lengthMoment n j μ ν η k := by
  apply sum_nonneg
  intro z _
  positivity

lemma lengthMoment_le (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4)
    (n j : ℕ) (μ ν : Fin 4) (k : ℕ) : lengthMoment n j μ ν η k≤responseBudget k/2 := by
  exact kernelMoment_le (fun z=>factorKernel n j μ ν 0 z)
    (fun y=>factorKernel_exp_decay n j μ ν 0 y) η hη hη' k

/-- Real Gram coefficient from both complex-factor components. -/
def gramPair (n j : ℕ) (μ ν : Fin 4) (z w : Site 4 n) : ℝ :=
  kernelPair (fun r=>factorKernel n j μ ν 0 r) z w

lemma gramPair_components (n j : ℕ) (μ ν : Fin 4) (z w : Site 4 n) :
    gramPair n j μ ν z w=
      referenceCoefficient n j μ ν false z*referenceCoefficient n j μ ν false w+
      referenceCoefficient n j μ ν true z*referenceCoefficient n j μ ν true w := by
  simp only [gramPair,kernelPair,referenceCoefficient,Bool.false_eq_true,ite_false,ite_true,
    Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

lemma gramPair_norm_le (n j : ℕ) (μ ν : Fin 4) (z w : Site 4 n) :
    |gramPair n j μ ν z w|≤‖factorKernel n j μ ν 0 z‖*‖factorKernel n j μ ν 0 w‖ := by
  exact kernelPair_norm_le (fun r=>factorKernel n j μ ν 0 r) z w

/-- The two actual quaternion rows contribute this counting Gram operator. -/
def referenceGram {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  kernelGram (fun z=>factorKernel n j μ ν 0 z) U f

lemma kernelGram_reference {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    kernelGram (fun z=>factorKernel n j μ ν 0 z) U f=referenceGram j U μ ν f := rfl

lemma referenceGram_pairs {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    referenceGram j U μ ν f=∑ z : Site 4 n,∑ w : Site 4 n,
      gramPair n j μ ν z w • word U (reverseWord (connectorWord 0 z)) (word U (connectorWord 0 w) f) := by
  simpa only [referenceGram,gramPair,kernelPair] using
    kernelGram_pairs (fun z=>factorKernel n j μ ν 0 z) U f

private lemma pair_lengthMoment (n j : ℕ) (μ ν : Fin 4) (η : ℝ) :
    (∑ z : Site 4 n,∑ w : Site 4 n,
      (‖factorKernel n j μ ν 0 z‖*Real.exp (η*(connectorLength 0 z:ℝ)))*
      (‖factorKernel n j μ ν 0 w‖*Real.exp (η*(connectorLength 0 w:ℝ)))*
      (connectorLength 0 z:ℝ)*((connectorLength 0 z:ℝ)+(connectorLength 0 w:ℝ)))=
      lengthMoment n j μ ν η 2*lengthMoment n j μ ν η 0+(lengthMoment n j μ ν η 1)^2 := by
  exact pair_kernelMoment (fun z=>factorKernel n j μ ν 0 z) η

/-- The actual pathwise curvature remainder, before replacing an integer
 displacement by its periodic representative. -/
def curvatureDefect {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  kernelCurvature (fun z=>factorKernel n j μ ν 0 z) U f

/-- Spatially weighted curvature error of the actual two-row Gram operator.
 The bound uses polynomial connector moments and is uniform in volume. -/
theorem curvatureDefect_moments {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (η : ℝ) (hη : 0≤η)
    (o : Site 4 n) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (curvatureDefect j U μ ν f)≤
      2*θ*(lengthMoment n j μ ν η 2*lengthMoment n j μ ν η 0+(lengthMoment n j μ ν η 1)^2)*weightedNorm η o f := by
  exact kernelCurvature_moments (fun z=>factorKernel n j μ ν 0 z) U θ hθ hreg η hη o f

/-- Volume- and reference-index-independent spatial bound for the actual
 curvature remainder of the two factor rows. -/
theorem curvatureDefect_weighted {n : ℕ} (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4)
    (o : Site 4 n) (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (curvatureDefect j U μ ν f)≤θ*curvatureBudget*weightedNorm η o f := by
  exact kernelCurvature_weighted (fun z=>factorKernel n j μ ν 0 z)
    (fun y=>factorKernel_exp_decay n j μ ν 0 y) η hη hη' o U θ hθ hreg f

/-- The actual periodic winding operator. Its paths and coefficients remain
 explicit even at a flat nontrivial holonomy. -/
def windingDefect {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  kernelWinding (fun z=>factorKernel n j μ ν 0 z) U f

/-- The reduced coefficient convolution; it still acts through the actual
 ordered covariant connectors of U. -/
def wrappedGram {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  kernelWrapped (fun z=>factorKernel n j μ ν 0 z) U f

lemma wrappedGram_autocorrelation {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    wrappedGram j U μ ν f=∑ r : Site 4 n,factorAutocorrelation n j μ ν r • word U (connectorWord 0 r) f := by
  simpa only [wrappedGram,factorAutocorrelation,kernelAutocorrelation] using
    kernelWrapped_autocorrelation (fun z=>factorKernel n j μ ν 0 z) U f

/-- Covariantization of the sampled identity-phase Gaussian coefficient.
 It is not the full charged multiplier at arbitrary flat holonomy. -/
def principalFilter {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) : WilsonCovariantEnergy.Field n :=
  ∑ r : Site 4 n,(precisionKernel n j μ ν 0 r).re • word U (connectorWord 0 r) f

lemma reserve_wrapped_principal {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    wilsonReserve • f+wrappedGram j U μ ν f=principalFilter j U μ ν f := by
  rw [principalFilter,wrappedGram_autocorrelation]
  simp_rw [←factorAutocorrelation_precision,add_smul,sum_add_distrib,ite_smul,zero_smul]
  rw [sum_ite_eq',ite_eq_left (mem_univ (0:Site 4 n))]
  have hz : connectorWord (0:Site 4 n) 0=[] := by simp [connectorWord,axisWord]
  simp only [hz,word]

/-- Exact nonlinear Gram/principal dictionary with its two distinct defects.
 No regularity premise is needed for the identity. -/
theorem referenceGram_decomposition {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    wilsonReserve • f+referenceGram j U μ ν f=
      principalFilter j U μ ν f+windingDefect j U μ ν f+curvatureDefect j U μ ν f := by
  rw [←reserve_wrapped_principal]
  have h := kernelGram_decomposition (fun z=>factorKernel n j μ ν 0 z) U f
  change referenceGram j U μ ν f=wrappedGram j U μ ν f+windingDefect j U μ ν f+curvatureDefect j U μ ν f at h
  rw [h]
  abel

/-- A single winding term only costs a factor two times its path travel.
 Fourier decay pays its winding event uniformly over all SU(2) fields. -/
lemma windingPair_tail {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4) (o : Site 4 n) (z w : Site 4 n)
    (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (gramPair n j μ ν z w • windingPair U z w f)≤
      (2*80000^2*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*
        Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (z,(0:Fin 4)))*
        Real.exp (-(factorDecayRate/2)*dist ((0:Site 4 n),(0:Fin 4)) (w,(0:Fin 4)))*weightedNorm η o f := by
  exact kernelWindingPair_tail (fun r=>factorKernel n j μ ν 0 r)
    (fun y=>factorKernel_exp_decay n j μ ν 0 y) U η hη hη' o z w f

/-- All-field winding control: even flat nontrivial holonomies are retained,
 and their periodic defect is exponentially small in the torus side. -/
theorem windingDefect_weighted {n : ℕ} (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4)
    (o : Site 4 n) (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (windingDefect j U μ ν f)≤
      windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8)*weightedNorm η o f := by
  exact kernelWinding_weighted (fun z=>factorKernel n j μ ν 0 z)
    (fun y=>factorKernel_exp_decay n j μ ν 0 y) η hη hη' o U f

/-- The actual nonlinear reference Gram is the sharper coefficient
 principal operator plus curvature and periodic winding errors. -/
theorem referenceGram_principal_error {n : ℕ} (η : ℝ) (hη : 0≤η) (hη' : η≤responseRate/4)
    (o : Site 4 n) (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm η o (wilsonReserve • f+referenceGram j U μ ν f-principalFilter j U μ ν f)≤
      (θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*weightedNorm η o f := by
  have he : wilsonReserve • f+referenceGram j U μ ν f-principalFilter j U μ ν f=
      curvatureDefect j U μ ν f+windingDefect j U μ ν f := by
    rw [referenceGram_decomposition]
    abel
  rw [he]
  exact (weightedNorm_add_le η o _ _).trans
    ((add_le_add (curvatureDefect_weighted η hη hη' o j U μ ν θ hθ hreg f)
      (windingDefect_weighted η hη hη' o j U μ ν f)).trans_eq (by ring))

/-- The fixed spatial rate is retained throughout the Gram/principal
 comparison; it is not selected after seeing the volume or background. -/
theorem referenceGram_principal_frozen {n : ℕ} (o : Site 4 n) (j : ℕ)
    (U : Link 4 n → SU2) (μ ν : Fin 4) (θ : ℝ) (hθ : 0≤θ) (hreg : Regular U θ)
    (f : WilsonCovariantEnergy.Field n) :
    weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o
      (wilsonReserve • f+referenceGram j U μ ν f-principalFilter j U μ ν f)≤
      (θ*curvatureBudget+windingBudget*Real.exp (-factorDecayRate*(n+3:ℝ)/8))*
        weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o f :=
  referenceGram_principal_error _ WilsonGaussianSourceLocality.frozenSpatialRate_pos.le frozen_rate_le o j U μ ν θ hθ hreg f

lemma curvatureDefect_flat {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (hreg : Regular U 0) (f : WilsonCovariantEnergy.Field n) : curvatureDefect j U μ ν f=0 := by
  have h := curvatureDefect_moments j U μ ν 0 le_rfl hreg 0 le_rfl 0 f
  simp only [weightedNorm_zero,mul_zero,zero_mul] at h
  funext x
  apply norm_eq_zero.mp
  exact le_antisymm ((norm_le_countingNorm _ x).trans h) (norm_nonneg _)

/-- Arbitrary flat backgrounds retain the entire winding defect; no
 constant Cartan form or trivial holonomy premise is imposed. -/
theorem referenceGram_flat {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (hflat : ∀ p : Plaquette 4 n,holonomy (fun i => U (linkAt p i))=1)
    (f : WilsonCovariantEnergy.Field n) :
    wilsonReserve • f+referenceGram j U μ ν f=principalFilter j U μ ν f+windingDefect j U μ ν f := by
  have hr : Regular U 0 := regular_of_plaquettes U 0 le_rfl (by
    intro p;simp only [hflat,WilsonKineticCompletion.chord,quaternion_one,sub_self,norm_zero];exact le_rfl)
  rw [referenceGram_decomposition,curvatureDefect_flat j U μ ν hr f,add_zero]

/-- A block of the covariant principal kernel, with the actual connector
 and all four real quaternion components retained. -/
def principalEntry {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x y : Site 4 n) : ℍ →L[ℝ] ℍ :=
  (precisionKernel n j μ ν 0 (y-x)).re •
    (SU2WilsonAveragedKernel.frame (WilsonKineticReference.connector U x y)
      (WilsonKineticReference.connector U x y)).toContinuousLinearEquiv.toContinuousLinearMap

lemma principalEntry_apply {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x y : Site 4 n) (q : ℍ) : principalEntry j U μ ν x y q=
      (precisionKernel n j μ ν 0 (y-x)).re • SU2WilsonAveragedKernel.frame
        (WilsonKineticReference.connector U x y) (WilsonKineticReference.connector U x y) q := rfl

lemma principalEntry_norm_le {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x y : Site 4 n) : ‖principalEntry j U μ ν x y‖≤‖precisionKernel n j μ ν 0 (y-x)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro q
  change ‖(precisionKernel n j μ ν 0 (y-x)).re •
      SU2WilsonAveragedKernel.frame (WilsonKineticReference.connector U x y) (WilsonKineticReference.connector U x y) q‖≤_
  rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)

/-- The operator entry dictionary is exact for the actual covariant
 principal filter, including its periodic connectors. -/
theorem principalFilter_entries {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (f : WilsonCovariantEnergy.Field n) (x : Site 4 n) :
    principalFilter j U μ ν f x=∑ y : Site 4 n,principalEntry j U μ ν x y (f y) := by
  have hp (z : Site 4 n) : (precisionKernel n j μ ν 0 z).re • word U (connectorWord 0 z) f x=
      principalEntry j U μ ν x (x+z) (f (x+z)) := by
    have hw : connectorWord x (x+z)=connectorWord 0 z := by
      simpa only [add_zero] using connectorWord_translate x 0 z
    rw [←hw,connectorWord_apply]
    rw [principalEntry_apply]
    simp only [add_sub_cancel_left,SU2WilsonAveragedKernel.frame_apply,
      SU2WilsonAveragedLinearization.quaternion_inv_star]
  simp only [principalFilter,Finset.sum_apply,Pi.smul_apply]
  simp_rw [hp]
  exact Equiv.sum_comp (Equiv.addLeft x) (fun y : Site 4 n => principalEntry j U μ ν x y (f y))

/-- The covariant principal blocks retain the sharper precision-kernel
 decay. Their actual connector is an isometry for every SU(2) field. -/
theorem principalEntry_decay {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x y : Site 4 n) : ‖principalEntry j U μ ν x y‖≤2*1107296256*Real.exp
      (-SU2WilsonAveragedGaussianAnalytic.precisionDecayRate*dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
  apply (principalEntry_norm_le j U μ ν x y).trans
  have hd : dist ((0:Site 4 n),(0:Fin 4)) (y-x,(0:Fin 4))=dist (x,(0:Fin 4)) (y,(0:Fin 4)) := by
    have h := dist_translateLink x ((0:Site 4 n),(0:Fin 4)) (y-x,(0:Fin 4))
    simpa only [translateLink,add_zero,add_sub_cancel] using h.symm
  simpa only [hd] using precisionKernel_decay n j μ ν 0 (y-x)

/-- An actual covariant principal row has the precision rate, uniformly
 in volume, reference index, background and row center. -/
theorem principalEntry_weighted_row {n : ℕ} (j : ℕ) (U : Link 4 n → SU2) (μ ν : Fin 4)
    (x : Site 4 n) :
    (∑ y : Site 4 n,Real.exp ((SU2WilsonAveragedGaussianAnalytic.precisionDecayRate/2)*
      dist (x,(0:Fin 4)) (y,(0:Fin 4)))*‖principalEntry j U μ ν x y‖)≤
      2*1107296256*exponentialVolumeBound 4 (SU2WilsonAveragedGaussianAnalytic.precisionDecayRate/2) := by
  have hp (y : Site 4 n) : Real.exp ((SU2WilsonAveragedGaussianAnalytic.precisionDecayRate/2)*
      dist (x,(0:Fin 4)) (y,(0:Fin 4)))*‖principalEntry j U μ ν x y‖≤
      2*1107296256*Real.exp (-(SU2WilsonAveragedGaussianAnalytic.precisionDecayRate/2)*
        dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by
    calc
      _≤Real.exp ((SU2WilsonAveragedGaussianAnalytic.precisionDecayRate/2)*dist (x,(0:Fin 4)) (y,(0:Fin 4)))*
          (2*1107296256*Real.exp (-SU2WilsonAveragedGaussianAnalytic.precisionDecayRate*dist (x,(0:Fin 4)) (y,(0:Fin 4)))) :=
        mul_le_mul_of_nonneg_left (principalEntry_decay j U μ ν x y) (Real.exp_nonneg _)
      _=_ := by rw [mul_left_comm,←Real.exp_add];congr 2;ring
  calc
    _≤∑ y : Site 4 n,2*1107296256*Real.exp (-(SU2WilsonAveragedGaussianAnalytic.precisionDecayRate/2)*
        dist (x,(0:Fin 4)) (y,(0:Fin 4))) := sum_le_sum (fun y _ => hp y)
    _=2*1107296256*∑ y : Site 4 n,Real.exp (-(SU2WilsonAveragedGaussianAnalytic.precisionDecayRate/2)*
        dist (x,(0:Fin 4)) (y,(0:Fin 4))) := by rw [mul_sum]
    _≤_ := mul_le_mul_of_nonneg_left
      (WilsonGaussianSourceLocality.site_exp_count n
        (half_pos SU2WilsonAveragedGaussianAnalytic.precisionDecayRate_pos) x) (by norm_num)

/-- A side threshold for the periodic defect, independent of reference
 index, background, spatial center and input field. -/
def windingSideFloor (ε : ℝ) : ℝ :=
  (8/factorDecayRate)*max 0 (Real.log (2*windingBudget/ε))

lemma winding_small {ε : ℝ} (hε : 0<ε) {L : ℝ} (hL : windingSideFloor ε≤L) :
    windingBudget*Real.exp (-factorDecayRate*L/8)≤ε/2 := by
  have hr : 0<2*windingBudget/ε := by positivity [windingBudget_pos]
  have hlog : Real.log (2*windingBudget/ε)≤factorDecayRate*L/8 := by
    have h := mul_le_mul_of_nonneg_left hL (div_nonneg factorDecayRate_pos.le (show (0:ℝ)≤8 by norm_num))
    dsimp only [windingSideFloor] at h
    have he : (factorDecayRate/8)*((8/factorDecayRate)*max 0 (Real.log (2*windingBudget/ε)))=
        max 0 (Real.log (2*windingBudget/ε)) := by field_simp [factorDecayRate_pos.ne']
    rw [he] at h
    exact (le_max_right _ _).trans (h.trans_eq (by ring))
  have hx := Real.exp_le_exp.mpr (neg_le_neg hlog)
  rw [Real.exp_neg (Real.log (2*windingBudget/ε)),Real.exp_log hr] at hx
  have hh := mul_le_mul_of_nonneg_left hx windingBudget_pos.le
  have he : windingBudget*(2*windingBudget/ε)⁻¹=ε/2 := by
    field_simp [windingBudget_pos.ne',hε.ne']
  simpa only [neg_div,neg_mul] using hh.trans_eq he

/-- The curvature and winding errors are simultaneously small at the
 frozen rate, at explicit coupling and side thresholds. This compares
 the constructed reference Gram; it does not identify the current action. -/
theorem referenceGram_principal_thermal {n : ℕ} (p ε β : ℝ)
    (hp : 0≤p) (hε : 0<ε) (hβ : 1≤β)
    (hfloor : (2*curvatureBudget*p/ε)^2≤β)
    (hside : windingSideFloor ε≤(n+3:ℝ)) (o : Site 4 n) (j : ℕ)
    (U : Link 4 n → SU2) (hreg : Regular U (p/Real.sqrt β))
    (μ ν : Fin 4) (f : WilsonCovariantEnergy.Field n) :
    weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o
      (wilsonReserve • f+referenceGram j U μ ν f-principalFilter j U μ ν f)≤
      ε*weightedNorm WilsonGaussianSourceLocality.frozenSpatialRate o f := by
  have hβp : 0<β := by linarith
  have hs : 0<Real.sqrt β := Real.sqrt_pos.mpr hβp
  have hh : 2*curvatureBudget*p/ε≤Real.sqrt β := by
    apply (sq_le_sq₀ (by positivity [curvatureBudget_pos]) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hβp.le]
    exact hfloor
  have hc : (p/Real.sqrt β)*curvatureBudget≤ε/2 := by
    have h := (div_le_iff₀ hε).mp hh
    have h' : (2*curvatureBudget*p)/Real.sqrt β≤ε :=
      (div_le_iff₀ hs).mpr (by simpa only [mul_comm] using h)
    calc
      _=((2*curvatureBudget*p)/Real.sqrt β)/2 := by ring
      _≤ε/2 := div_le_div_of_nonneg_right h' (by norm_num)
  have hw := winding_small hε hside
  apply (referenceGram_principal_frozen o j U μ ν (p/Real.sqrt β) (div_nonneg hp hs.le) hreg f).trans
  exact mul_le_mul_of_nonneg_right (by linarith only [hc,hw]) (weightedNorm_nonneg _ _ f)


end Mettapedia.QuantumTheory.YangMills.WilsonCovariantFourierProduct
