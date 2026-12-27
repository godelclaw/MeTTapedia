import Mettapedia.Combinatorics.WitnessRigidity.BinaryGridLocal

/-!
# Expansion in the binary cube basis
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
open Finset DynamicCover Profile Priced SpokeFit MenuForce Matrix
open scoped Classical

variable {V K : Type*} [Field K] [Fintype V]

def letterOf (b : Bool) : Colour := if b then 1 else 0
def cube (b : V → Bool) (i : V) := letterOf (b i)
def opposite (b : V → Bool) (i : V) := letterOf (!(b i))

theorem values (z : Colour) (h : z ≠ 2) : ∃ b, z = letterOf b := by decide +revert

theorem cube_ext {f g : (V → Colour) → K} (hf : On univ f) (hg : On univ g)
    (test : ∀ b, f (cube b) = g (cube b)) : f = g := by
  have eq (s : Finset V) (y : V → Colour) (outside : ∀ i ∉ s, y i ≠ 2) :
      f y = g y := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      choose b hb using fun i => values _ (outside i (notMem_empty _))
      rw [show y = cube b from funext hb]
      exact test b
    | @insert i t hi ih =>
      have step (c : Colour) (ne : c ≠ 2) :
          f (Function.update y i c) = g (Function.update y i c) := by
        apply ih
        intro j hj
        by_cases e : j = i
        · simpa [e]
        rw [Function.update_of_ne e]
        exact outside j (by simp [e,hj])
      by_cases last : y i = 2
      · have d : Function.update y i 2 = y := by rw [← last,Function.update_eq_self]
        have e := hf.1 i (mem_univ i) y
        rw [step 0 (by decide),step 1 (by decide),← hg.1 i (mem_univ i) y,d] at e
        exact e
      simpa using step _ last
  exact funext fun y => eq univ y (by simp)

noncomputable def axis (K : Type*) [Field K] (b : V → Bool) (y : V → Colour) :=
  ∏ i, neq K (opposite b i) (y i)

theorem at_cube (K : Type*) [Field K] (b c : V → Bool) :
    axis K b (cube c) = if b = c then 1 else 0 := by
  rw [axis,MenuForce.product]
  have h (u v : Bool) : letterOf v ≠ letterOf (!u) ↔ u = v := by decide +revert
  have eq : (∀ i, cube c i ≠ opposite b i) ↔ b = c := by
    simp only [cube,opposite,h,funext_iff]
  simp only [eq]

theorem expand (zero : (2:K) = 0) {f : (V → Colour) → K} (hf : On univ f)
    (y : V → Colour) :
    ∑ b : V → Bool, f (cube b) * axis K b y = f y := by
  suffices h : (fun z => ∑ b : V → Bool, f (cube b) * axis K b z) = f from congrFun h y
  refine cube_ext ?_ hf ?_
  · refine ⟨?_,by simp⟩
    intro i hi z
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    rw [← mul_add]
    exact congrArg _ ((mask zero (opposite b) univ).1 i hi z)
  intro c
  simp [at_cube]

end Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
