import Mettapedia.QuantumTheory.YangMills.CenteredWall
import Mettapedia.QuantumTheory.YangMills.WilsonSymmetricVariation
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAngularPrice

/-!
# Sharp one-link variation bound on the selected cell crossings

A plaquette is affine in the only crossing link it can contain. Only
the six incidences per link enter the paired action inequality.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Wall

open CenteredConnectors CenteredWords
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonBlockIntegration.Thermal (potential_eq scalar scalar_bounds)
open WilsonBianchi (potential_inverse potential_conjugate)
open SU2WilsonAveragedLinearization (quaternion_inv_star)

private lemma one (g u : SU2) :
    potential (g*u) + potential (g⁻¹*u) ≤ 2*potential u + 2*potential g := by
  have he : quaternion g + quaternion g⁻¹ = (2 * scalar g) • (1 : ℍ) := by
    rw [quaternion_inv_star,scalar_eq_quaternion_re]
    ext <;> simp [two_mul]
  have ht : scalar (g*u) + scalar (g⁻¹*u) = 2 * scalar g * scalar u := by
    rw [scalar_eq_quaternion_re (g*u),scalar_eq_quaternion_re (g⁻¹*u),quaternion_mul,quaternion_mul,
      ← Quaternion.re_add,← add_mul,he,smul_mul_assoc,one_mul,scalar_eq_quaternion_re u]
    rfl
  have hh := mul_nonneg (potential_bounds u).1 (potential_bounds g).1
  simp only [potential_eq] at hh ⊢
  linarith

private lemma one_inside (g u v : SU2) :
    potential (u*g*v) + potential (u*g⁻¹*v) ≤ 2*potential (u*v) + 2*potential g := by
  have h := one (u*g*u⁻¹) (u*v)
  rw [potential_conjugate, show (u*g*u⁻¹)⁻¹ = u*g⁻¹*u⁻¹ by group] at h
  simpa only [mul_assoc,inv_mul_cancel_left] using h

variable {n : Axis → ℕ} [∀ i, NeZero (n i)] {k : ℕ}

private lemma first {B : Type} [AddCommGroup B] (e : Axis → B)
    (X U : Field B SU2) (x : B) (i j : Axis)
    (h1 : X (x,j) = 1) (h2 : X (x+e i,j) = 1)
    (h3 : X (x,i) = 1 ∨ X (x+e j,i) = 1) :
    potential (face e (X*U) x (i,false) (j,false)) +
    potential (face e (X⁻¹*U) x (i,false) (j,false)) ≤
      2 * potential (face e U x (i,false) (j,false)) +
      2 * (potential (X (x,i)) + potential (X (x+e j,i))) := by
  have hz : potential (1:SU2) = 0 := by
    have := norm_quaternion_sub_one_sq (1:SU2)
    simp at this
    linarith
  simp only [face,CenteredWords.read,delta,Bool.false_eq_true,↓reduceIte,
    Pi.mul_apply,Pi.inv_apply,h1,h2,inv_one,one_mul,mul_inv_rev,inv_inv]
  rcases h3 with h|h
  · rw [h,inv_one,one_mul,hz,zero_add]
    simpa only [inv_inv,potential_inverse,mul_assoc] using
      one_inside (X (x+e j,i))⁻¹ (U (x,i)*U (x+e i,j)*(U (x+e j,i))⁻¹) (U (x,j))⁻¹
  · rw [h,inv_one,mul_one,hz,add_zero]
    simpa only [mul_assoc] using
      one (X (x,i)) (U (x,i)*U (x+e i,j)*(U (x+e j,i))⁻¹*(U (x,j))⁻¹)


private lemma pair (hk : 1 ≤ k)
    {X : Field (Box (dilate k n)) SU2} (hx : ∀ l, l ∉ links k n → X l = 1)
    (U : Field (Box (dilate k n)) SU2) (x : Box (dilate k n))
    {i j : Axis} (h : i ≠ j) :
    let e := unit (dilate k n)
    potential (face e (X*U) x (i,false) (j,false)) +
    potential (face e (X⁻¹*U) x (i,false) (j,false)) ≤
      2 * potential (face e U x (i,false) (j,false)) +
      2 * (potential (X (x,i)) + potential (X (x+e j,i)) +
           (potential (X (x,j)) + potential (X (x+e i,j)))) := by
  let e := unit (dilate k n)
  dsimp only
  rcases sparse hk x h with ⟨hu,hv,hw⟩|⟨hu,hv,hw⟩
  · simp only [face_swap _ _ _ (j,false) (i,false),potential_inverse]
    apply (first e X U x j i (hx _ hu) (hx _ hv) (hw.imp (hx _) (hx _))).trans
    linarith only [(potential_bounds (X (x,i))).1,(potential_bounds (X (x+e j,i))).1]
  · apply (first e X U x i j (hx _ hu) (hx _ hv) (hw.imp (hx _) (hx _))).trans
    linarith only [(potential_bounds (X (x,j))).1,(potential_bounds (X (x+e i,j))).1]

theorem action_bound (hk : 1 ≤ k)
    {X : Field (Box (dilate k n)) SU2} (hx : ∀ l, l ∉ links k n → X l = 1)
    (U : Field (Box (dilate k n)) SU2) :
    let e := unit (dilate k n)
    action e (X*U) + action e (X⁻¹*U) ≤
      2*action e U + 12 * ∑ l, potential (X l) := by
  let e := unit (dilate k n)
  let f (i j : Axis) := if i = j then 0 else linkCost X i + linkCost X j
  have hp (i j : Axis) :
      planeCost e (X*U) (i,false) (j,false) + planeCost e (X⁻¹*U) (i,false) (j,false)
        ≤ 2 * planeCost e U (i,false) (j,false) + 4 * f i j := by
    by_cases h : i = j
    · subst j
      simp [plane_zero, f]
    have hs := sum_le_sum (s := univ) (fun x _ => pair hk hx U x h)
    have he (a b) : ∑ x, potential (X (x+e a,b)) = linkCost X b :=
      Equiv.sum_comp (Equiv.addRight (e a)) (fun y => potential (X (y,b)))
    dsimp only [e] at he
    simp only [sum_add_distrib,←mul_sum,he] at hs
    simp only [f,h,↓reduceIte]
    unfold planeCost linkCost at *
    linarith only [hs]
  have hv := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => hp i j))
  simp only [sum_add_distrib,←mul_sum,← two_action] at hv
  have hf : ∑ i, ∑ j, f i j = 6 * ∑ i, linkCost X i := by
    simp +decide [Axis,Fin.sum_univ_four,f]
    ring
  rw [hf] at hv
  have he : ∑ l, potential (X l) = ∑ i, linkCost X i := by
    rw [Fintype.sum_prod_type,sum_comm]
    rfl
  rw [he]
  linarith only [hv]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Wall
