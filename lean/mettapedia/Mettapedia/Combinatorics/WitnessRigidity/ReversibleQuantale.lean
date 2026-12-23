import Mettapedia.Combinatorics.WitnessRigidity.ReversibleWeakness

/-!
# Quantale requirements and marked worlds

A lower bound on Goertzel's pair-event weakness is upward under
inclusion of admitted worlds. The resource criterion thus applies
without any relabeling invariance. A binary weight detects whether
the admitted population contains a marked world.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise Classical ENNReal
open Equiv Finset Mettapedia.Algebra.QuantaleWeakness

variable {I A Q : Type*} [Fintype I] [Monoid Q] [CompleteLattice Q]
    {letter : A → Perm I} {b r : ℕ}

noncomputable def score (wf : WeightFunction (Finset I) Q) (F : Set (Finset I)) :=
  weakness wf (inducedPairEvent F.toFinset)

theorem score_mono (wf : WeightFunction (Finset I) Q) :
    Monotone (score wf) := by
  intro F V h
  apply weakness_mono
  have sub : F.toFinset ⊆ V.toFinset :=
    fun _ e => Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp e))
  exact Finset.product_subset_product sub sub

theorem quantale_iff [LinearOrder I] (gen : generates letter) (s : Finset I)
    (wf : WeightFunction (Finset I) Q) (base peak : Q) :
    meets letter s b r (fun F => base ≤ score wf F) (fun F => peak ≤ score wf F) ↔
      ∃ B : Finset I, B.Nonempty ∧ B.card ≤ s.card ∧ s.card < B.card + b ∧
        (Fintype.card I).choose B.card ≤ r ∧ peak ≤ score wf (worlds s.card B) ∧
        ∀ D : Finset I, D.card = B.card → base ≤ score wf (worlds s.card D) :=
  requirements gen (fun _ _ h e => e.trans (score_mono wf h))
    (fun _ _ h e => e.trans (score_mono wf h))

noncomputable def marked (P : Set (Finset I)) : WeightFunction (Finset I) ℝ≥0∞ :=
  ⟨fun z => if z ∈ P then 1 else 0⟩

theorem marked_iff (P F : Set (Finset I)) :
    1 ≤ score (marked P) F ↔ ∃ z ∈ F, z ∈ P := by
  unfold score weakness inducedPairEvent
  constructor
  · intro h
    by_contra! no
    have le : (1 : ℝ≥0∞) ≤ 0 := by
      apply h.trans
      apply sSup_le
      rintro _ ⟨⟨x,y⟩,mem,rfl⟩
      have out := no x (Set.mem_toFinset.mp (mem_product.mp mem).1)
      simp [marked,out]
    exact one_ne_zero (le_antisymm le bot_le)
  rintro ⟨z,hz,mark⟩
  apply le_sSup
  have mem := Set.mem_toFinset.mpr hz
  exact ⟨(z,z),mem_product.mpr ⟨mem,mem⟩,by simp [marked,mark]⟩

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
