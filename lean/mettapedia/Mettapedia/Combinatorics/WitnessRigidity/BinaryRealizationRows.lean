import Mettapedia.Combinatorics.WitnessRigidity.BinaryRealizationTiles

/-!
# A division-free comparison with the generic completion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
open Finset Matrix MvPolynomial PrimitiveRows WideMinors LaminarMinors GenericCompletion ReachableRows
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J} {D : Table r J K} [Fintype J]

structure Anchored (s : Finset (Fin r)) (D : Table r J K) : Prop where
  bits : ∀ i ∈ s, binary (D i)
  one : s.Nonempty → ∃ h ∈ s, D h = 1

noncomputable def forget (r : ℕ) (J K : Type*) [Field K] :
    Poly (Labels r J) K →+* Poly (Labels r J) K :=
  eval₂Hom C (fun p => if p.2 = none then 0 else X p)

theorem Anchored.compare (h : Anchored s D) :
    (model s D).map (forget r J K) = hybrid s D := by
  apply Matrix.ext
  intro i k
  rw [Matrix.map_apply]
  by_cases hi : i ∈ s
  · rcases h.bits i hi k with hz | ho
    · simp [fixed hi,forget,hybrid,hi,hz]
    simp [fixed hi,forget,hybrid,hi,ho]
  simp [free hi,forget,hybrid,hi]

theorem Anchored.live (h : Anchored s D) (ne : minors (hybrid s D) j ≠ 0) :
    minors (model s D) j ≠ 0 := by
  intro zero
  apply ne
  rw [← h.compare,← map_minors,zero,map_zero]

theorem Anchored.large (h : Anchored s D) (big : Large (hybrid s D)) :
    Large (model s D) := by
  obtain ⟨k,hk⟩ := big
  exact ⟨k,h.live hk⟩

theorem Anchored.recover (h : Anchored s D) {i : Fin r} (hi : i ∈ s) :
    ∃ l, (1 - X (i,none) : Poly (Labels r J) K) • hybrid s D i =
      model s D i - (X (i,none) : Poly (Labels r J) K) • model s D l := by
  obtain ⟨l,hl,e⟩ := h.one ⟨i,hi⟩
  refine ⟨l,?_⟩
  funext k
  rcases h.bits i hi k with hz | ho
  · simp [fixed hi,fixed hl,hybrid,hi,e,hz]
  simp [fixed hi,fixed hl,hybrid,hi,e,ho]

theorem Anchored.within (h : Anchored s D) : Within (hybrid s D) (model s D) := by
  intro i
  by_cases hi : i ∈ s
  · obtain ⟨l,eq⟩ := h.recover hi
    have ne : (1 - X (i,none) : Poly (Labels r J) K) ≠ 0 := by
      intro zero
      have impossible := congrArg (forget r J K) zero
      simp [forget] at impossible
    intro c
    let x := (X (i,none) : Poly (Labels r J) K)
    have e : (1-x) • (hybrid s D i ∘ c) =
        (model s D i ∘ c) - x • (model s D l ∘ c) :=
      congrArg (fun w : J → Poly (Labels r J) K => w ∘ c) eq
    rw [← mul_eq_zero_iff_left ne,← smul_eq_mul,← smul_dotProduct,e,sub_dotProduct,
      smul_dotProduct,WideMinors.reflexive (model s D) i c,WideMinors.reflexive (model s D) l c,
      smul_zero,sub_zero]
  have e : hybrid s D i = model s D i := by
    funext k; simp [hybrid,hi,free hi]
  rw [e]
  exact WideMinors.reflexive _ _

end Mettapedia.Combinatorics.WitnessRigidity.BinaryRealization
