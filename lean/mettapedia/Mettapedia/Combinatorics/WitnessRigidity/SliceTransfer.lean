import Mettapedia.Combinatorics.WitnessRigidity.ObservationEquations

/-!
# Degree transfer under a lower-degree perturbation

The unperturbed readout needs interpolation only on the support of a
mask. The perturbed one need not take values there. In a product with
`a` original factors we pay for at most min(a,k) of them.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Slice
open Finset Observation
variable {X Y K : Type*} [Field K] {V : Set (X → K)} {U : Set (Y → K)}
  {P Q : X → Y} {w : X → K} {e t r k d : ℕ}

theorem shorten (p : ∀ f ∈ U, (fun x => f (P x)) ∈ power V (e+t))
    (fit : ∀ f : Y → K, ∃ g ∈ power U k, ∀ x, w x ≠ 0 → g (P x) = f (P x))
    {a : ℕ} {f : Y → K} (h : f ∈ power U a) :
    ∃ g ∈ power V (min a k * (e+t)), ∀ x, w x ≠ 0 → g x = f (P x) := by
  rcases le_total a k with ha|ha
  · rw [min_eq_left ha]
    exact ⟨_,pullback P p h,fun _ _ => rfl⟩
  · rw [min_eq_right ha]
    obtain ⟨g,b,z⟩ := fit f
    exact ⟨_,pullback P p b,z⟩

theorem transfer (p : ∀ f ∈ U, (fun x => f (P x)) ∈ power V (e+t))
    (delta : ∀ f ∈ U, (fun x => f (Q x) - f (P x)) ∈ power V e)
    (mask : w ∈ power V r)
    (fit : ∀ f : Y → K, ∃ g ∈ power U k, ∀ x, w x ≠ 0 → g (P x) = f (P x))
    {h : Y → K} (test : h ∈ power U d) :
    (fun x => w x * h (Q x)) ∈ power V (r + (d*e + k*t)) := by
  classical
  let W := power V (r + (d*e + k*t))
  apply power_induction (P := fun h => (fun x => w x * h (Q x)) ∈ W) _ _ test
  · constructor
    · simp only [mul_zero]
      exact W.zero_mem
    · intro a b ha hb
      simp only [mul_add]
      exact W.add_mem ha hb
    · intro c f hf
      simp only [mul_left_comm _ c]
      exact W.smul_mem c hf
  intro n hn u hu
  let D (i : Fin n) (x : X) := u i (Q x) - u i (P x)
  let A (S : Finset (Fin n)) (y : Y) := ∏ i ∈ S, u i y
  let B (S : Finset (Fin n)) (x : X) := ∏ i ∈ univ \ S, D i x
  have eq (x : X) : w x * ∏ i, u i (Q x) =
      ∑ S ∈ (univ : Finset (Fin n)).powerset, w x * (A S (P x) * B S x) := by
    unfold A B
    rw [← mul_sum,← prod_add]
    simp [D]
  simp_rw [eq]
  apply Observation.sum
  intro S _
  have orig : A S ∈ power U S.card := by
    simpa only [sum_const_nat (fun _ _ => rfl),mul_one] using
      product S u (fun _ => 1) (fun i _ => observe (hu i))
  have small : B S ∈ power V (#(univ \ S) * e) := by
    have q := product (univ \ S) D (fun _ => e) (fun i _ => delta _ (hu i))
    rwa [sum_const_nat (fun _ _ => rfl)] at q
  obtain ⟨g,hg,eg⟩ := shorten p fit orig
  have same : (fun x => w x * (A S (P x) * B S x)) = fun x => w x * (g x * B S x) := by
    ext x
    by_cases z : w x = 0
    · simp [z]
    · rw [eg x z]
  rw [same]
  apply power_mono _ (multiply mask (multiply hg small))
  apply Nat.add_le_add_left
  have a : min #S k + #(univ \ S) ≤ d := by
    have b := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ,Fintype.card_fin] at b
    omega
  have b := Nat.mul_le_mul_right e a
  have c := Nat.mul_le_mul_right t (min_le_right S.card k)
  rw [add_mul] at b
  rw [mul_add]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Slice
