import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeWitness

/-!
# One-quarter detection and an exact test from any centre
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset Cross Cross.Ternary Turn
variable {I Y : Type*} [DecidableEq I] [Fintype I] [AddCommGroup Y] [Module F Y]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y}
  {μ ν : Y →ₗ[F] F} {x : Word I} {i : I}

def hits (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (i : I) :=
  (sample I).filter (active L B i)

def fails (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) :=
  (sample I).filter (fun x => ∃ i, active L B i x)

theorem quarter (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (n : ¬quietAt L B i) : (sample I).card ≤ 4 * (hits L B i).card := by
  unfold quietAt at n
  push Not at n
  obtain ⟨x,t,h⟩ := n
  obtain ⟨μ,ν,v⟩ := witness sep t (show active L B i x from h)
  apply (density (grid I) (quadratic μ ν L B i) (mem_sample.mpr t) v).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y f
  obtain ⟨u,b⟩ := mem_filter.mp f
  exact mem_filter.mpr ⟨u,detect (mem_sample.mp u) b⟩

theorem local_iff (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (t : signs x) : quietAt L B i ↔
      ∀ l : List (I × Bool), l.length ≤ 2 → ¬active L B i (walk act l x) := by
  constructor
  · intro q l _ a
    exact (q _ (mem_sample.mp ((grid I).closed l (mem_sample.mpr t)))).elim a.1 a.2
  intro g y s
  by_contra! h
  obtain ⟨μ,ν,v⟩ := witness sep s (show active L B i y from h)
  apply v
  apply on_ball (grid I) (quadratic μ ν L B i) (mem_sample.mpr t) _ y (mem_sample.mpr s)
  intro l b
  by_contra k
  exact g l b (detect (mem_sample.mp ((grid I).closed l (mem_sample.mpr t))) k)

theorem global_iff (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (t : signs x) : Test d L B ↔
      ∀ l : List (I × Bool), l.length ≤ 2 → ∀ i, ¬active L B i (walk act l x) := by
  constructor
  · exact fun p l h i => (local_iff sep t).mp (SignRank.quiet p i) l h
  intro g
  have q : Ternary.quiet L B :=
    fun y s i => (local_iff sep t).mpr (fun l h => g l h i) y s
  exact ⟨sep,SignRank.rank_of_quiet q⟩

theorem dichotomy (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y) :
    (Test d L B ∧ fails L B = ∅) ∨ (¬Test d L B ∧ (sample I).card ≤ 4 * (fails L B).card) := by
  by_cases p : Test d L B
  · left
    refine ⟨p,eq_empty_of_forall_notMem ?_⟩
    intro x h
    obtain ⟨a,i,v⟩ := mem_filter.mp h
    exact (SignRank.quiet p i x (mem_sample.mp a)).elim v.1 v.2
  right
  refine ⟨p,?_⟩
  obtain ⟨i,q⟩ : ∃ i, ¬quietAt L B i := by
    by_contra! n
    exact p ⟨sep,SignRank.rank_of_quiet (fun y s i => n i y s)⟩
  apply (quarter sep q).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x f
  obtain ⟨a,b⟩ := mem_filter.mp f
  exact mem_filter.mpr ⟨a,i,b⟩

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
