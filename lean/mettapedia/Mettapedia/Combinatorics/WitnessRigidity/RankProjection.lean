import Mettapedia.Combinatorics.WitnessRigidity.FilteredRank

/-!
# Affine recovery from the dimension of centered readings

Sampling the residual space at a basis of evaluations determines
all centered affine forms on the support. Interpolation implements
each sample with at most one more physical coordinate.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Filtration

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x : Finset ι} {i : ι} {b : Bool} {m r : ℕ}
  {U V : Submodule F (Finset ι → F)} {S : Finset (Finset ι)}

/-- All centered affine readings, identified on the support of f. -/
def residualSpace (f : Finset ι → F) (Y : Finset ι) : Submodule F (Finset ι → F) where
  carrier := {u | ∃ g, Centered f Y g ∧ f*g = u}
  zero_mem' := by
    refine ⟨0,⟨⟨0,fun _ => 0,by simp⟩,?_⟩,mul_zero _⟩
    intro y _
    simp [face]
  add_mem' := by
    rintro _ _ ⟨g,d,rfl⟩ ⟨h,e,rfl⟩
    exact ⟨_,d.add e,mul_add f g h⟩
  smul_mem' := by
    rintro a _ ⟨g,d,rfl⟩
    exact ⟨_,d.scale a,by ext x; simp [mul_comm,mul_left_comm]⟩

theorem full (f : Finset ι → F) (Y : Finset ι) : Family f Y (residualSpace f Y) :=
  fun _ hu => hu

omit [DecidableEq ι] in
theorem samples (V : Submodule F (Finset ι → F)) :
    ∃ D : Finset (Finset ι), D.card ≤ finrank F V ∧ ∀ u ∈ V, ZeroOn D u → u = 0 := by
  classical
  induction n : finrank F V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases zero : V = ⊥
    · exact ⟨∅,by simp,fun _ hu _ => by simpa [zero] using hu⟩
    obtain ⟨u,mem,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot zero
    obtain ⟨x,nz⟩ : ∃ x, u x ≠ 0 := by
      by_contra! a
      exact ne (funext a)
    have := drop mem nz
    obtain ⟨D,s,sep⟩ := ih (finrank F (annihilate V x)) (by omega)
      (V := annihilate V x) rfl
    refine ⟨insert x D,(card_insert_le ..).trans (by omega),?_⟩
    intro f hf z
    exact sep f ⟨hf,LinearMap.mem_ker.mpr (z x (mem_insert_self ..))⟩
      (fun a ha => z a (mem_insert_of_mem ha))

theorem project (p : Pivot f Y) :
    ∃ S, Y ⊆ S ∧ S.card ≤ Y.card + finrank F (residualSpace f Y) ∧ AffineProjection f S := by
  obtain ⟨D,w,sep⟩ := samples (residualSpace f Y)
  obtain ⟨S,sub,sz,h⟩ := p.interpolate D
  refine ⟨S,sub,by omega,h.exact ?_⟩
  intro g hg z a
  apply live_iff.mp a
  exact sep _ ⟨g,hg,rfl⟩ fun x hx => by simp [z x hx]

theorem rank_bound (p : Pivot f Y) (t : 4 * weight f < 7 * 2^Y.card) :
    finrank F (residualSpace f Y) ≤ 2 := (full f Y).rank_lt p t

end Filtration

end Mettapedia.Combinatorics.WitnessRigidity
