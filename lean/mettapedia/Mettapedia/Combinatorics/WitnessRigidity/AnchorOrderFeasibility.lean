import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderRigidity

/-!
# Two potential certificates also allow a change of the feasibility relation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

def forbidden (T : X → X → Prop) (i j : X) : ℝ := if T i j then 0 else 1

theorem standard (ht : ∀ i, T i i) : Normal (forbidden T) := fun i => ite_eq_left (ht i)

theorem power_iff [Fintype I] (T : X → X → Prop) (x y : I → X) :
    Power I T x y ↔ bill (forbidden T) x y ≤ 0 := by
  constructor
  · intro h
    exact sum_nonpos fun i _ => (ite_eq_left (h i)).le
  intro h i
  have hn (j) (_ : j ∈ univ) : 0 ≤ forbidden T (x j) (y j) := by
    unfold forbidden
    split <;> norm_num
  have hu := (single_le_sum hn (mem_univ i)).trans h
  by_contra ht
  norm_num [forbidden,ht] at hu

theorem split :
    Refines R c T p ↔ Refines R c R p ∧ Refines R c R (forbidden T) := by
  constructor
  · intro h
    exact ⟨fun n x y hb he => ⟨he.1,(h n x y hb he).2⟩,fun n x y hb he =>
      ⟨he.1,(power_iff T x y).mp (h n x y hb he).1⟩⟩
  exact fun h n x y hb he =>
    ⟨(power_iff T x y).mpr (h.2 n x y hb he).2,(h.1 n x y hb he).2⟩

theorem complete [Fintype X] (hc : Normal c) (hp : Normal p) (ht : ∀ i, T i i) :
    Refines R c T p ↔ Certificate R c p ∧ Certificate R c (forbidden T) := by
  rw [split,duality hc hp,duality hc (standard ht)]

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
