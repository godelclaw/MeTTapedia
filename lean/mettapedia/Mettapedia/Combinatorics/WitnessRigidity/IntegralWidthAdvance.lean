import Mettapedia.Combinatorics.WitnessRigidity.IntegralWidthBasis

/-!
# Preserving later ranks with linear combinations of residuals
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
open Finset Matrix PrefixRank Module
open scoped Classical nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

variable {U E : Type*} [Fintype U] [Fintype E] [Nonempty E] {n m w : ℕ}

theorem mix_rank (f : U → Word E (n+1) → K)
    (C : Matrix (Fin w) (U × E) K) (m : ℕ) :
    (joint (C * front f) m).rank ≤ (joint f (m+1)).rank := by
  let c := cons (Classical.arbitrary E) (n := n)
  let A := (joint f (m+1)).submatrix id c
  apply le_trans _ (rank_submatrix_le (joint f (m+1)) id c)
  change _ ≤ A.rank
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j,x⟩,rfl⟩
  let r (i : U × E) := (i.1,cons i.2 x)
  have e : (joint (C * front f) m).row (j,x) = ∑ i, C j i • A.row (r i) := by
    funext y
    simp [joint,front,c,A,r,splice_cons,Matrix.mul_apply]
  rw [e]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r i,rfl⟩)

def liftFamily (f : U → Word E n → R) : U → Word E n → K :=
  fun i x => algebraMap R K (f i x)

theorem step {f : U → Word E (n+1) → R} (h : Shared (liftFamily K f) w) :
    ∃ (L : E → Matrix U (Fin w) R) (g : Fin w → Word E n → R),
      Shared (liftFamily K g) w ∧ ∀ u a y, f u (cons a y) = ∑ i, L a u i * g i y := by
  have le : ((front f).map (algebraMap R K)).rank ≤ w :=
    (front_rank (liftFamily K f)).trans (h 1 (by omega))
  obtain ⟨T,G,C,eq,c⟩ := integral_factor K le
  refine ⟨fun a => Matrix.of fun u i => T (u,a) i,G,?_,?_⟩
  · intro m hm
    change (joint (G.map (algebraMap R K)) m).rank ≤ _
    rw [c,Matrix.map_mul]
    exact (mix_rank K (liftFamily K f) _ m).trans (h _ (by omega))
  · intro u a y
    exact congrArg (fun M => M (u,a) y) eq

end Mettapedia.Combinatorics.WitnessRigidity.IntegralWidth
