import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankControls
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Generating the rows of a narrow matrix

Over a commutative Bézout ring, a finite family in R^w generates
a module with at most w generators. Eliminate one coordinate using
a generator of the ideal of leading entries. No division is used.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BezoutWidth
open Finset Matrix PrefixRank
open scoped Classical

variable {A B R : Type*} [CommRing R] {w : ℕ}

open Submodule

def headless (w : ℕ) (R : Type*) [CommRing R] : (Fin w → R) →ₗ[R] (Fin (w+1) → R) where
  toFun x := Fin.cons 0 x
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' c x := by funext i; cases i using Fin.cases <;> simp

theorem leading [Fintype A] [IsBezout R] (f : A → Fin (w+1) → R) :
    ∃ v ∈ span R (Set.range f), ∀ i, ∃ c : R, f i 0 = c * v 0 := by
  let I : Ideal R := span R (Set.range fun i => f i 0)
  let _ := IsBezout.isPrincipal_of_FG I (fg_span (Set.finite_range _))
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun R (v := fun i => f i 0)).mp
    (IsPrincipal.generator_mem I)
  let v := ∑ i, a i • f i
  have e : v 0 = IsPrincipal.generator I := by simpa [v] using ha
  refine ⟨v,(mem_span_range_iff_exists_fun R).mpr ⟨a,rfl⟩,fun i => ?_⟩
  rw [e]
  exact (IsPrincipal.mem_iff_eq_smul_generator I).mp (subset_span ⟨i,rfl⟩)

theorem mapped_rows (z : (Fin w → R) →ₗ[R] (Fin (w+1) → R))
    (P : Submodule R (Fin (w+1) → R)) (x : A → Fin w → R) :
    (∀ i, z (x i) ∈ P) ↔ span R (Set.range x) ≤ P.comap z := by
  rw [span_le,Set.range_subset_iff]
  rfl

theorem generators [Fintype A] [IsBezout R] (f : A → Fin w → R) :
    ∃ g : Fin w → Fin w → R, span R (Set.range g) = span R (Set.range f) := by
  induction w with
  | zero =>
    refine ⟨0,le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)⟩
    · rintro _ ⟨i,rfl⟩
      exact Fin.elim0 i
    · intro v _
      rw [Subsingleton.elim v 0]
      exact zero_mem _
  | succ w ih =>
    obtain ⟨v,hv,h⟩ := leading f
    choose c hc using h
    let small (i : A) (j : Fin w) := f i j.succ - c i * v j.succ
    let z := headless w R
    have e (i : A) : z (small i) = f i - c i • v := by
      funext j
      cases j using Fin.cases with
      | zero => simp [z,headless,hc]
      | succ j => simp [z,headless,small]
    obtain ⟨g,hg⟩ := ih small
    let G : Fin (w+1) → Fin (w+1) → R := Fin.cons v (z ∘ g)
    have transfer (P : Submodule R (Fin (w+1) → R)) :
        (∀ j, z (g j) ∈ P) ↔ (∀ i, z (small i) ∈ P) := by
      rw [mapped_rows z P g,mapped_rows z P small,hg]
    refine ⟨G,le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)⟩
    · rintro _ ⟨j,rfl⟩
      cases j using Fin.cases with
      | zero => simpa [G] using hv
      | succ j =>
        simp only [G,Fin.cons_succ,Function.comp_apply]
        apply (transfer _).mpr _ j
        intro i
        rw [e]
        exact sub_mem (subset_span ⟨i,rfl⟩) (smul_mem _ _ hv)
    · rintro _ ⟨i,rfl⟩
      have h : z (small i) ∈ span R (Set.range G) :=
        (transfer (span R (Set.range G))).mp (fun j => subset_span ⟨j.succ,by simp [G]⟩) i
      rw [e] at h
      have a : v ∈ span R (Set.range G) := subset_span ⟨0,by simp [G]⟩
      exact (sub_add_cancel (f i) (c i • v)) ▸ add_mem h (smul_mem _ _ a)

end Mettapedia.Combinatorics.WitnessRigidity.BezoutWidth
