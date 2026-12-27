import Mettapedia.Combinatorics.WitnessRigidity.LocalDistributionRange

/-!
# Signed laws on an arbitrary family of measured sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

abbrev Visible (V : Type*) := Finset V → Prop

def Lower (F : Visible V) := ∀ ⦃s t⦄, s ⊆ t → F t → F s

abbrev Data (V A M : Type*) := Finset V → (V → A) → M

def observe (w : (V → A) → M) : Data V A M :=
  fun s a => ∑ b ∈ univ with Agrees s b a, w b

structure Consistent (F : Visible V) (p : Data V A M) : Prop where
  local_eq : ∀ s, F s → ∀ a b, Agrees s a b → p s a = p s b
  extension : ∀ s, ∀ i ∉ s, F (insert i s) → ∀ a,
    ∑ c : A, p (insert i s) (Function.update a i c) = p s a

def Realizes (F : Visible V) (p : Data V A M) (w : (V → A) → M) :=
  ∀ s, F s → ∀ a, observe w s a = p s a

def support (d a : V → A) := univ.filter fun i => a i ≠ d i

def Sparse (d : V → A) (F : Visible V) (w : (V → A) → M) :=
  ∀ a, ¬ F (support d a) → w a = 0

theorem observe_empty (w : (V → A) → M) (a : V → A) :
    observe w ∅ a = ∑ b, w b := by simp [observe,Agrees]

theorem observe_local (w : (V → A) → M) (h : Agrees s a b) :
    observe w s a = observe w s b := by
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun hz i hi => (hz i hi).trans (h i hi),fun hz i hi => (hz i hi).trans (h i hi).symm⟩

theorem observe_extension (w : (V → A) → M) {i : V} (hi : i ∉ s) (a : V → A) :
    ∑ c : A, observe w (insert i s) (Function.update a i c) = observe w s a := by
  symm
  unfold observe
  rw [← sum_fiberwise _ (fun b : V → A => b i) w]
  apply sum_congr rfl
  intro c _
  apply sum_congr _ (fun _ _ => rfl)
  ext b
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hb,he⟩ j hj
    rcases mem_insert.mp hj with rfl|hs
    · simpa using he
    · rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hs))]
      exact hb j hs
  · intro h
    refine ⟨fun j hj => ?_,?_⟩
    · have he := h j (mem_insert_of_mem hj)
      rwa [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))] at he
    · simpa using h i (mem_insert_self _ _)

theorem coherent (F : Visible V) (w : (V → A) → M) : Consistent F (observe w) :=
  ⟨fun _ _ _ _ => observe_local w,fun _ _ hi _ => observe_extension w hi⟩

omit [DecidableEq V] [Fintype A] in
theorem mem_support {i : V} : i ∈ support d a ↔ a i ≠ d i := by simp [support]

omit [DecidableEq V] [Fintype A] in
theorem support_mono (h : Agrees (support d a) b a) : support d a ⊆ support d b := by
  intro i hi
  exact mem_support.mpr ((h i hi).symm ▸ (mem_support.mp hi))

omit [DecidableEq V] [Fintype A] in
theorem proper_subset (h : Agrees (support d a) b a) (hne : b ≠ a) :
    support d a ⊂ support d b := by
  refine ⟨support_mono h,fun hb => hne ?_⟩
  funext i
  by_cases hi : i ∈ support d a
  · exact h i hi
  · have hc : i ∉ support d b := fun he => hi (hb he)
    exact (not_ne_iff.mp (mt mem_support.mpr hc)).trans (not_ne_iff.mp (mt mem_support.mpr hi)).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
