import Mettapedia.Combinatorics.WitnessRigidity.TriggerUniform

/-!
# Extremizers when the only forbidden parameter is the size of the cross
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
open Finset
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E F : Finset I} {i j : I}
variable {x y : Pair I} {X Y : Finset (Pair I)} {a b : Option Bool}
variable {Γ Δ : Finset I → Prop} {σ τ : Finset I → Bool} {b₁ b₂ : Bool}
variable {t : ℕ}

def bound (I : Type) [Fintype I] (t : ℕ) :=
  ∑ j ∈ range t, (Fintype.card I).choose j * 2^(Fintype.card I - j)

theorem size_sharp :
    ((∀ x ∈ X, ∀ y ∈ X, cross y x = ∅ → (cross x y).card ≠ t) ∧ X.card = bound I t) ↔
      Sharp univ (uniform t) X := by
  have he : (model univ (uniform (I := I) t)).card = bound I t :=
    (maximum (uniform t)).unique (avoid_size I t)
  rw [← he]
  exact ⟨fun h => ⟨by rw [cube_all];exact subset_univ _,h.1,h.2⟩,fun h => ⟨h.safe,h.size⟩⟩

theorem uniform_equality (ht : 2 ≤ t) :
    ((∀ x ∈ X, ∀ y ∈ X, cross y x = ∅ → (cross x y).card ≠ t) ∧ X.card = bound I t) ↔
      ∃ b : Bool, ∀ x, x ∈ X ↔ (if b then active x else passive x).card < t := by
  have hn : ¬ uniform t (∅ : Finset I) := by unfold uniform; simp; omega
  have he (b : Bool) (x : Pair I) :
      x ∈ oriented univ (uniform t) (fun _ => b) ↔
        (if b then active x else passive x).card < t := by
    rw [oriented,mem_filter,cube_all,and_iff_right (mem_univ _)]
    exact uniform_color b x
  rw [size_sharp,classify hn]
  constructor
  · rintro ⟨σ,hs,rfl⟩
    obtain ⟨b,hb⟩ := constant_sign ht hs
    rw [hb]
    exact ⟨b,he b⟩
  rintro ⟨b,hb⟩
  refine ⟨fun _ => b,fun _ _ _ _ _ _ _ _ _ => rfl,?_⟩
  ext x
  exact (hb x).trans (he b x).symm

theorem singleton_equality :
    ((∀ x ∈ X, ∀ y ∈ X, cross y x = ∅ → (cross x y).card ≠ 1) ∧ X.card = bound I 1) ↔
      ∃ f : I → Bool, ∀ x, x ∈ X ↔ ∀ i, x i ≠ some (f i) := by
  have hn : ¬ uniform 1 (∅ : Finset I) := by simp [uniform]
  have he (τ : Finset I → Bool) (x : Pair I) :
      x ∈ oriented univ (uniform 1) τ ↔ ∀ i, x i ≠ some (τ {i}) := by
    rw [oriented,mem_filter,cube_all,and_iff_right (mem_univ _)]
    constructor
    · intro h i hi
      have hh : Edge (uniform 1) {i} := uniform_edge.mpr (card_singleton _)
      cases hs : τ {i}
      · exact h.2 _ (singleton_subset_iff.mpr (mem_passive.mpr (by rwa [hs] at hi))) ⟨hh,hs⟩
      exact h.1 _ (singleton_subset_iff.mpr (mem_active.mpr (by rwa [hs] at hi))) ⟨hh,hs⟩
    intro h
    constructor
    · intro T ht hh
      obtain ⟨i,rfl⟩ := card_eq_one.mp (uniform_edge.mp hh.1)
      exact h i ((mem_active.mp (singleton_subset_iff.mp ht)).trans (congrArg some hh.2.symm))
    intro T ht hh
    obtain ⟨i,rfl⟩ := card_eq_one.mp (uniform_edge.mp hh.1)
    exact h i ((mem_passive.mp (singleton_subset_iff.mp ht)).trans (congrArg some hh.2.symm))
  rw [size_sharp,classify hn]
  constructor
  · rintro ⟨σ,_,rfl⟩
    exact ⟨fun i => σ {i},he σ⟩
  rintro ⟨f,h⟩
  let σ (T : Finset I) := decide (∃ i ∈ T, f i = true)
  refine ⟨σ,one_consistent _ _,?_⟩
  ext x
  rw [he,h]
  simp [σ]

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Rigidity
