import Mettapedia.Combinatorics.WitnessRigidity.ObservationEquations

/-!
# Polynomial cost on the current promise

Only the values taken on the current branch matter. In particular
the cost of selecting a value uses its local alphabet.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

variable {X K : Type*} [Field K] {V : Set (X → K)} {S : Set X}
  {f g : X → K} {d r s k : ℕ} {D : Finset K}

def Fits (V : Set (X → K)) (S : Set X) (d : ℕ) (f : X → K) :=
  ∃ g ∈ power V d, ∀ x ∈ S, g x = f x

theorem fits (u : f ∈ power V d) : Fits V S d f :=
  ⟨_,u,fun _ _ => rfl⟩

namespace Fits

theorem law : LinearLaw (Fits V S d) := by
  refine ⟨fits (constant 0),?_,?_⟩
  · rintro a b ⟨u,h,p⟩ ⟨v,k,q⟩
    exact ⟨_,(power V d).add_mem h k,fun x hx => congrArg₂ (· + ·) (p x hx) (q x hx)⟩
  rintro c a ⟨u,h,p⟩
  exact ⟨_,(power V d).smul_mem c h,fun x hx => congrArg (c * ·) (p x hx)⟩

theorem mono (le : d ≤ r) (u : Fits V S d f) : Fits V S r f := by
  obtain ⟨g,h,w⟩ := u
  exact ⟨g,power_mono le h,w⟩

theorem congr (u : Fits V S d f) (h : ∀ x ∈ S, f x = g x) : Fits V S d g := by
  obtain ⟨v,t,w⟩ := u
  exact ⟨v,t,fun x hx => (w x hx).trans (h x hx)⟩

theorem mul (a : Fits V S d f) (b : Fits V S r g) :
    Fits V S (d+r) (fun x => f x * g x) := by
  obtain ⟨u,h,p⟩ := a
  obtain ⟨v,k,q⟩ := b
  exact ⟨_,multiply h k,fun x hx => congrArg₂ (· * ·) (p x hx) (q x hx)⟩

theorem prod {I : Type*} (A : Finset I) (f : I → X → K) (w : I → ℕ)
    (h : ∀ i ∈ A, Fits V S (w i) (f i)) :
    Fits V S (∑ i ∈ A, w i) (fun x => ∏ i ∈ A, f i x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (fits (S := S) (V := V) (d := 0) (constant 1))
  | @insert i A hi ih =>
    simp_rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem test [DecidableEq K] (h : Fits V S d f) (vals : ∀ x ∈ S, f x ∈ D)
    (a : K) (ha : a ∈ D) :
    Fits V S ((#D-1)*d) (fun x => if f x = a then 1 else 0) := by
  obtain ⟨g,hg,e⟩ := h
  let B := (D.erase a).image (fun u => u-a)
  have size : #B ≤ #D-1 := card_image_le.trans_eq (card_erase_of_mem ha)
  have low : (fun x => g x - a) ∈ power V d := (power V d).sub_mem hg (constant a)
  refine ⟨_,power_mono (Nat.mul_le_mul_right _ size) (exclude_mem_power B low),?_⟩
  intro x hx
  simp only [e x hx]
  split
  · rename_i eq; rw [eq,sub_self,exclude_zero]
  · rename_i ne
    exact exclude_mem (sub_ne_zero.mpr ne) (mem_image.mpr
      ⟨f x,mem_erase.mpr ⟨ne,vals x hx⟩,rfl⟩)

end Fits

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
