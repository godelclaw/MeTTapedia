import Mettapedia.Combinatorics.WitnessRigidity.PrivateCover

/-!
# Exact memory for all allowed additive observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A L X R : Type*} [Fintype X] [AddCommGroup R]
variable {J S : Finset A} {d b y z : A → L} {i : A}
variable {f : X → A → L} {u v : X → R}
variable [Fintype L] [Fintype A] {H : Finset (Finset A)}

theorem summary_add (H : Finset (Finset A)) (b : A → L) (f : X → A → L) (u v : X → R) :
    summary H b f (u+v) = summary H b f u + summary H b f v := by
  funext w
  simp only [summary,marginal,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem same_future :
    summary H b f u = summary H b f v ↔
      ∀ a : X → R, ∀ J, Allowed H J → ∀ y, marginal f (u+a) J y = marginal f (v+a) J y := by
  constructor
  · intro h a
    apply (summary_iff (b := b)).mp
    rw [summary_add,summary_add,h]
  · intro h
    exact summary_iff.mpr (by simpa using h 0)

/-- Extend a table by zero outside the distinguished rows. -/
def pad (T : Finset (A → L)) (u : ↥T → R) (y : A → L) := if h : y ∈ T then u ⟨y,h⟩ else 0

theorem marginal_pad (T : Finset (A → L)) (u : ↥T → R) (J : Finset A) (y : A → L) :
    marginal id (pad T u) J y = marginal Subtype.val u J y := by
  unfold marginal
  have he : (∑ z ∈ T, if agrees J y z then pad T u z else 0) =
      ∑ z : T, if agrees J y z.val then u z else 0 := by
    rw [← sum_attach]
    simp [pad]
  rw [← he]
  exact (sum_subset (subset_univ T) (by intro z _ h; simp [pad,h])).symm

theorem summary_pad (H : Finset (Finset A)) (b : A → L) (u : ↥(basis H b) → R) :
    summary H b id (pad (basis H b) u) = summary H b Subtype.val u := by
  funext w
  exact marginal_pad _ _ _ _

variable [Fintype R]

theorem summary_surjective (H : Finset (Finset A)) (b : A → L) :
    Function.Surjective (summary H b (id : (A → L) → _) (R := R)) := by
  intro t
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective
    (private_injective (R := R) (basis_private H b) b) t
  exact ⟨pad _ u,(summary_pad H b u).trans hu⟩

/-- An arbitrary state sufficient for the allowed marginals needs at
least as many values as the summary, even for nonlinear storage. -/
theorem memory_bound {Q : Type*} [Fintype Q] (H : Finset (Finset A)) (b : A → L)
    (state : ((A → L) → R) → Q)
    (hs : ∀ u v, state u = state v →
      ∀ J, Allowed H J → ∀ y, marginal id u J y = marginal id v J y) :
    Fintype.card R ^ (basis H b).card ≤ Fintype.card Q := by
  have he : Function.Injective (state ∘ pad (R := R) (basis H b)) := by
    intro u v h
    have hh := (summary_iff (b := b)).mpr (hs _ _ h)
    rw [summary_pad,summary_pad] at hh
    exact private_injective (basis_private H b) b hh
  simpa only [Fintype.card_fun,Fintype.card_coe] using Fintype.card_le_of_injective _ he

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
