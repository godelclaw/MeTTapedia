import Mettapedia.Combinatorics.WitnessRigidity.ComparisonRows

/-!
# Additive squares characterize integer affine scores on a Boolean cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Finset
open scoped Classical

variable {X Y I : Type*}

noncomputable section

abbrev Cube (I : Type*) := I → Bool
abbrev Score (I : Type*) := Cube I → ℤ
abbrev Map (X Y I : Type*) := X → Y → Cube I

def bit (b : Bool) : ℤ := if b then 1 else 0

def balanced (a b c d : Cube I) : Prop :=
  ∀ i, bit (a i) + bit (b i) = bit (c i) + bit (d i)

def affine (f : Score I) :=
  ∀ a b c d, balanced a b c d → f a + f b = f c + f d

theorem affine_const (n : ℤ) : affine (fun _ : Cube I => n) :=
  fun _ _ _ _ _ => rfl

theorem affine_bit (i : I) : affine (fun z => bit (z i)) :=
  fun _ _ _ _ h => h i

theorem affine.add {f g : Score I} (h : affine f) (j : affine g) :
    affine (fun z => f z + g z) := by
  intro a b c d e
  have t := h a b c d e
  have u := j a b c d e
  dsimp
  omega

theorem affine.scale {f : Score I} (h : affine f) (n : ℤ) :
    affine (fun z => n * f z) := by
  intro a b c d e
  simpa only [mul_add] using congrArg (n * ·) (h a b c d e)

theorem weighted (s : Finset I) (w : I → ℤ) :
    affine (fun z => ∑ i ∈ s, w i * bit (z i)) := by
  intro a b c d h
  simp only [← sum_add_distrib,← mul_add,h _]

def mask (s : Finset I) : Cube I := fun i => decide (i ∈ s)

theorem affine.increments {f : Score I} (h : affine f) (s : Finset I) :
    f (mask s) = f (mask ∅) + ∑ i ∈ s, (f (mask {i}) - f (mask ∅)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih =>
    have e : balanced (mask (insert i s)) (mask ∅) (mask s) (mask {i}) := by
      intro j
      by_cases a : j = i
      · simp [bit,mask,a,n]
      simp [bit,mask,a]
    have t := h _ _ _ _ e
    rw [sum_insert n]
    omega

theorem affine_iff [Fintype I] {f : Score I} :
    affine f ↔ ∃ (c : ℤ) (w : I → ℤ), ∀ z, f z = c + ∑ i, w i * bit (z i) := by
  constructor
  · intro h
    refine ⟨f (mask ∅),fun i => f (mask {i}) - f (mask ∅),?_⟩
    intro z
    let s := univ.filter (fun i => z i = true)
    have e : mask s = z := by funext i; simp [s,mask]
    have step := h.increments s
    rw [e] at step
    simpa only [s,sum_filter,bit,mul_ite,mul_one,mul_zero] using step
  rintro ⟨c,w,h⟩
  rw [funext h]
  exact (affine_const _).add (weighted _ _)

end

end Mettapedia.Combinatorics.WitnessRigidity.Comparison
