import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankControls
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Integral representatives for a finite row family

Over a principal ideal domain the span of the rows is free. Map a
basis into the fraction field to bound its size, keeping both changes
of generators over the original ring.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
open Finset Matrix PrefixRank Module
open scoped Classical nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

variable {A B : Type*} [Fintype A] [Fintype B] {w : ℕ}

noncomputable def rows (M : Matrix A B R) := Submodule.span R (Set.range M.row)

noncomputable def embed (R : Type*) [CommRing R] [Algebra R K] (B : Type*) :
    (B → R) →ₗ[R] (B → K) :=
  LinearMap.pi fun b => (Algebra.linearMap R K).comp (LinearMap.proj b)

theorem rows_le (M : Matrix A B R) :
    finrank R (rows M) ≤ (M.map (algebraMap R K)).rank := by
  let T := Submodule.span K (Set.range (M.map (algebraMap R K)).row)
  have incl : rows M ≤ (T.restrictScalars R).comap (embed K R B) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change (M.map (algebraMap R K)).row i ∈ T
    exact Submodule.subset_span ⟨i,rfl⟩
  let g : rows M →ₗ[R] T :=
    ((embed K R B).comp (rows M).subtype).codRestrict (T.restrictScalars R)
      (fun x => incl x.property)
  have inj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    funext b
    apply IsFractionRing.injective R K
    exact congrArg (fun z : T => z.val b) he
  let b := finBasis R (rows M)
  have hi := b.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr inj)
  have le := (hi.localization K R⁰).fintype_card_le_finrank
  rw [Fintype.card_fin] at le
  rw [rank_eq_finrank_span_row]
  exact le

theorem integral_factor {M : Matrix A B R} (h : (M.map (algebraMap R K)).rank ≤ w) :
    ∃ (L : Matrix A (Fin w) R) (G : Matrix (Fin w) B R) (C : Matrix (Fin w) A R),
      M = L * G ∧ G = C * M := by
  let b := finBasis R (rows M)
  let i := Fin.castLEEmb ((rows_le K M).trans h)
  let g : Fin w → rows M := Function.extend i b 0
  let G : Matrix (Fin w) B R := Matrix.of fun j => (g j).val
  have eq : Submodule.span R (Set.range G.row) = rows M := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j,rfl⟩
      exact (g j).property
    · have hspan : ⊤ ≤ (Submodule.span R (Set.range G.row)).comap (rows M).subtype := by
        rw [← b.span_eq]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j,rfl⟩
        exact Submodule.subset_span
          ⟨i j,congrArg Subtype.val (i.injective.extend_apply b 0 j)⟩
      intro x hx
      exact hspan (show (⟨x,hx⟩ : rows M) ∈ ⊤ from trivial)
  have old (a : A) : M.row a ∈ Submodule.span R (Set.range G.row) := by
    rw [eq]
    exact Submodule.subset_span ⟨a,rfl⟩
  have new (j : Fin w) : G.row j ∈ Submodule.span R (Set.range M.row) := (g j).property
  choose L el using fun a => (Submodule.mem_span_range_iff_exists_fun R).mp (old a)
  choose C ec using fun j => (Submodule.mem_span_range_iff_exists_fun R).mp (new j)
  refine ⟨Matrix.of L,G,Matrix.of C,?_,?_⟩
  · ext a t
    simpa [Matrix.mul_apply] using (congrFun (el a) t).symm
  · ext j t
    simpa [Matrix.mul_apply] using (congrFun (ec j) t).symm

end Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
