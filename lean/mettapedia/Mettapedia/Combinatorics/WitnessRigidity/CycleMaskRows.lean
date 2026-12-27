import Mettapedia.Combinatorics.WitnessRigidity.CycleMaskOrbits

/-!
# Row masks and algebraic compatibility for arbitrary maps
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleMask
open Finset OrderedBlocks BlockMobius Equiv
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

def families (I : Type*) [Fintype I] [DecidableEq I] := partials (minimum 2) (univ : Finset I)

def related (p : Parts I) (i j : I) := ∃ b ∈ p, i ∈ b ∧ j ∈ b

def accepts (p : Parts I) (i j : I) : Prop :=
  if i ∈ cover p then j ≠ i ∧ related p i j else j = i ∨ j ∈ cover p

def mask (p : Parts I) (i j : I) : ℤ := if accepts p i j then 1 else 0

def passes (p : Parts I) (f : I → I) := ∀ i, accepts p i (f i)

def compatible (p : Parts I) (σ : Perm I) := cover p = σ.support ∧ ∀ b ∈ p, stable σ b

variable {p : Parts I} {i j : I} {b : Finset I} {f : I → I}

omit [Fintype I] in
theorem covered : i ∈ cover p ↔ ∃ b ∈ p, i ∈ b := mem_biUnion

theorem unique (hp : p ∈ families I) (hb : b ∈ p) (hi : i ∈ b)
    (g : related p i j) : j ∈ b := by
  obtain ⟨c,a,t,e⟩ := g
  by_cases d : b = c
  · rwa [d]
  exact False.elim (disjoint_left.mp ((member.mp hp).2 b hb c a d) hi t)

omit [Fintype I] in
theorem inside (h : passes p f) (hi : i ∈ cover p) :
    f i ≠ i ∧ related p i (f i) := by
  simpa only [accepts,ite_eq_left hi] using h i

omit [Fintype I] in
theorem outside (h : passes p f) (hi : i ∉ cover p) :
    f i = i ∨ f i ∈ cover p := by
  simpa only [accepts,ite_eq_right hi] using h i

theorem entry (p : Parts I) (f : I → I) :
    (∏ i, mask p i (f i)) = if passes p f then 1 else 0 := by
  by_cases h : passes p f
  · rw [ite_eq_left h]
    exact prod_eq_one fun i _ => ite_eq_left (h i)
  rw [ite_eq_right h]
  obtain ⟨i,a⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right a)

end

end Mettapedia.Combinatorics.WitnessRigidity.CycleMask
