import Mettapedia.Combinatorics.WitnessRigidity.BalancedCubeBoundary

/-!
# A cut expansion for each rooted branch
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
open Finset JointTest FairCube BalanceTree RootPacking
open scoped Classical

variable {I : Type*}

noncomputable section

local instance : DecidableEq (Vertex I) := fun a b => Classical.propDecidable (a = b)

def delta (d : Vertex I → I) (f : Vec I → ℝ) (z : Vertex I) :=
  f z.val - f (FairCube.flip (d z) z.val)

structure Branch (S : Finset (Vertex I)) (d : Vertex I → I)
    (T : Vertex I → Finset (Vertex I)) : Prop where
  bounded : ∀ z ∈ S, T z ⊆ S
  expand : ∀ f : Vec I → ℝ, ∀ x ∈ S, f x.val - f blank =
    ∑ z ∈ S, if x ∈ T z then delta d f z else 0

variable {i j : I} {x y : Vertex I} {U : Finset (Vertex I)}
variable {S : Finset (Vertex I)} {d : Vertex I → I}
    {T : Vertex I → Finset (Vertex I)}

def stretch (T : Vertex I → Finset (Vertex I)) (x y z : Vertex I) :=
  if z = y then {y} else if x ∈ T z then insert y (T z) else T z

theorem Branch.add (h : Branch S d T) (hx : x ∈ S) (hy : y ∉ S)
    (hi : FairCube.flip i x.val = y.val) :
    Branch (insert y S) (Function.update d y i) (stretch T x y) := by
  have hn (z) (hz : z ∈ S) : z ≠ y := by rintro rfl; contradiction
  have ho (z) (hz : z ∈ S) : y ∉ T z := fun he => hy (h.bounded _ hz he)
  constructor
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · simp [stretch]
    · simp only [stretch,ite_eq_right (hn z hz)]
      split
      · exact insert_subset (mem_insert_self _ _) ((h.bounded _ hz).trans (subset_insert _ _))
      · exact (h.bounded _ hz).trans (subset_insert _ _)
  · intro f a ha
    rw [sum_insert hy]
    rcases mem_insert.mp ha with he|ha
    · subst a
      have hh : FairCube.flip i y.val = x.val := by rw [← hi,twice]
      have h₀ : (∑ z ∈ S, if y ∈ stretch T x y z then
          delta (Function.update d y i) f z else 0) = f x.val - f blank := by
        rw [h.expand f x hx]
        apply sum_congr rfl
        intro z hz
        by_cases hc : x ∈ T z <;> simp [stretch,hc,hn z hz,ho z hz,delta]
      rw [h₀]
      simp [stretch,delta,hh]
    have h₁ : a ≠ y := hn a ha
    simp only [stretch,ite_true,mem_singleton,ite_eq_right h₁,zero_add]
    rw [h.expand f a ha]
    apply sum_congr rfl
    intro z hz
    by_cases hc : x ∈ T z <;> simp [hn z hz,hc,h₁,delta]

theorem branch (h : Built edge (unit i) S) :
    ∃ d T, Branch S d T := by
  induction h with
  | start =>
    refine ⟨fun _ => i,fun _ => {unit i},fun _ _ => Subset.rfl,fun f x hx => ?_⟩
    rw [mem_singleton.mp hx]
    simp [delta,unit]
  | @add V a b _ ha hr ih =>
    obtain ⟨d,T,h⟩ := ih
    obtain ⟨j,hj⟩ := hr
    by_cases hb : b ∈ V
    · rw [insert_eq_of_mem hb]
      exact ⟨d,T,h⟩
    exact ⟨_,_,h.add ha hb hj⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCube
