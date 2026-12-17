import Mettapedia.Combinatorics.WitnessRigidity.PairReadFlat

/-!
# Quadratic interaction forces a full trit per disjoint pair for a fixed sketch
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module F V]
  {a : I → V} {A B : Finset I} {i j : I}
variable {K : Type*} [Field K] {p : Bool → Bool → K}

def Reads (a : I → V) (f : Finset I → K) :=
  ∀ y, Circuit.Fits (bits K id) {x | sketch a x = y} 1 f

theorem obstruction (d : Disjoint A B) (hi : i ∈ A) (hj : j ∈ B)
    (u : a i ∈ space F a (A.erase i)) (v : a j ∈ space F a (B.erase j))
    (mixed : Coupled p) (h : Reads a (value p i j)) : False := by
  obtain ⟨x,l,s,g⟩ := switch hi u
  obtain ⟨y,r,t,k⟩ := switch hj v
  obtain ⟨f,low,correct⟩ := h (sketch a (x false) + sketch a (y false))
  have ds (b c) : Disjoint (x b) (y c) := d.mono (l b) (r c)
  have read (b c) : f (x b ∪ y c) = p b c := by
    have le : i ∉ y c := fun m => disjoint_left.mp d hi (r c m)
    have ri : j ∉ x b := fun m => disjoint_right.mp d hj (l b m)
    rw [correct]
    · simp [value,le,ri,s,t]
    change sketch a _ = _
    rw [sketch_union _ (ds b c)]
    cases b <;> cases c <;> simp [g,k]
  have z := affine_flat ds low
  unfold Flat at z
  simp only [read] at z
  exact mixed z

variable [Fintype I] [Module.Finite F V] {π : I → I}

theorem matching_bound (t : Function.Involutive π) (ne : ∀ i, π i ≠ i)
    (tests : ∀ i, ∃ f : Bool → Bool → K, Coupled f ∧ Reads a (value f i (π i))) :
    Fintype.card I ≤ 2 * finrank F V := by
  by_contra! h
  obtain ⟨i,A,B,d,u,v,j,k⟩ := rank_or_match t ne h a
  obtain ⟨f,c,r⟩ := tests i
  exact obstruction d u v j k c r

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
