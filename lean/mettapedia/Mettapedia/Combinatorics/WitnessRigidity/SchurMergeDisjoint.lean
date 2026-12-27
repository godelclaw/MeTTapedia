import Mettapedia.Combinatorics.WitnessRigidity.SchurMergeBlock

/-!
# Disjoint merges preserve each other's hypotheses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem tally_same (w : I → ℚ) (eq : ∀ i ∈ s, x i = y i) :
    tally w s x = tally w s y :=
  sum_congr rfl fun i hi => by rw [eq i hi]

omit [Fintype I] in
theorem collapse_disjoint (d : Disjoint s t) (w v x : I → ℚ) :
    tally w t (collapse v s x) = tally w t x :=
  tally_same w fun _ m => collapse_out _ _ (fun n => disjoint_left.mp d n m)

omit [Fintype I] in
theorem collapse_pair (d : Disjoint s t) (w l r x y : I → ℚ) :
    tally w t (collapse l s x * collapse r s y) = tally w t (x*y) := by
  apply tally_same
  intro i hi
  have n : i ∉ s := fun m => disjoint_left.mp d m hi
  rw [Pi.mul_apply,collapse_out _ _ n,collapse_out _ _ n,Pi.mul_apply]

omit [Fintype I] in
theorem Factors.keep (p : Factors w l r t A B) (d : Disjoint s t) (f g : I → ℚ) :
    Factors w l r t (shrink f s A) (shrink g s B) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [collapse_pair d,collapse_disjoint d,collapse_disjoint d,p x hx y hy]

omit [Fintype I] in
theorem collapse_fixed (d : Disjoint s t) (yes : t.Nonempty) (hx : x ∈ (collapse w t).ker)
    (v : I → ℚ) : collapse v s x = x := by
  have z (i) (m : i ∈ s) := ((mem_collapse_ker yes).mp hx).1 i (disjoint_left.mp d m)
  have k : tally v s x = 0 := sum_eq_zero fun i m => by rw [z i m,mul_zero]
  funext i
  by_cases hi : i ∈ s
  · rw [collapse_in _ _ hi,z _ hi,k]
  exact collapse_out _ _ hi

omit [Fintype I] in
theorem Block.keep (m : Block w t A B) (d : Disjoint s t) (p : Factors v l r s A B) :
    Block w t (shrink l s A) (shrink r s B) := by
  obtain ⟨f,g,h⟩ := m.pure
  refine ⟨m.yes,m.weights,?_,?_,f,g,h.keep d l r⟩
  · rw [p.shrink_mul]
    exact fun x hx => ⟨x,m.ker hx,collapse_fixed d m.yes hx v⟩
  intro k
  apply m.live
  exact fun x hx y hy => (collapse_pair d w l r x y).symm.trans
    (k _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
