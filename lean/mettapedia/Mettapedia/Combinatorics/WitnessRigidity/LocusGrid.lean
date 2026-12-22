import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Monomial spaces on finite coordinate grids

Each coordinate has a local reduction for its next power. We use
both signs and unrestricted trits in the same grid.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Locus
open scoped Classical
open Finset Module
variable {I X K : Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev Index (b : I → ℕ) := ∀ i, Fin (b i + 1)

def weight {b : I → ℕ} (a : Index b) := ∑ i, (a i).val

def budget (b : I → ℕ) (d : ℕ) := univ.filter (fun a : Index b => weight a ≤ d)

def cost (b : I → ℕ) (d : ℕ) := #(budget b d)

def term (p : X → I → K) {b : I → ℕ} (a : Index b) (x : X) :=
  ∏ i, p x i ^ (a i).val

def space (p : X → I → K) (b : I → ℕ) (d : ℕ) :=
  Submodule.span K (↑((budget b d).image (term p)) : Set (X → K))

def Grid (p : X → I → K) (b : I → ℕ) :=
  ∀ (i : I) (a : Fin (b i + 1)), ∃ t : Fin (b i + 1),
    t.val ≤ a.val + 1 ∧ ∀ x, p x i ^ t.val = p x i ^ a.val * p x i

variable {b : I → ℕ} {d e : ℕ} {p : X → I → K} {f : X → K}

theorem generate (p : X → I → K) {a : Index b} (h : weight a ≤ d) :
    term p a ∈ space p b d :=
  Submodule.subset_span (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem mono (p : X → I → K) (b : I → ℕ) (h : d ≤ e) : space p b d ≤ space p b e := by
  apply Submodule.span_mono
  intro u m
  obtain ⟨a,r,rfl⟩ := mem_image.mp m
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp r).2.trans h⟩)

theorem one (p : X → I → K) (b : I → ℕ) : (fun _ => (1 : K)) ∈ space p b 0 := by
  let a : Index b := fun _ => 0
  have t := generate p (a := a) (d := 0) (by simp [weight,a])
  rw [show (fun _ : X => (1 : K)) = term p a by funext x; simp [term,a]]
  exact t

theorem Grid.shift (g : Grid p b) (i : I) {a : Index b} (w : weight a ≤ d) :
    (fun x => term p a x * p x i) ∈ space p b (d+1) := by
  obtain ⟨t,l,r⟩ := g i (a i)
  let a' : Index b := Function.update a i t
  have same {j} (n : j ≠ i) : a' j = a j := Function.update_of_ne n _ _
  have bound : weight a' ≤ d+1 := by
    unfold weight at w ⊢
    rw [← sum_erase_add _ _ (mem_univ i)] at w ⊢
    have e : ∑ j ∈ univ.erase i, (a' j).val = ∑ j ∈ univ.erase i, (a j).val :=
      sum_congr rfl fun j h => by rw [same (mem_erase.mp h).1]
    rw [e,show a' i = t from Function.update_self ..]
    omega
  have eq : (fun x => term p a x * p x i) = term p a' := by
    funext x
    unfold term
    rw [← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ
      (fun j => p x j ^ (a' j).val) (mem_univ i),mul_assoc]
    have e : ∏ j ∈ univ.erase i, p x j ^ (a' j).val =
        ∏ j ∈ univ.erase i, p x j ^ (a j).val :=
      prod_congr rfl fun j h => by rw [same (mem_erase.mp h).1]
    rw [e,show a' i = t from Function.update_self ..,r]
  exact eq.symm ▸ generate p bound

end Mettapedia.Combinatorics.WitnessRigidity.Locus
