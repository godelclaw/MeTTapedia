import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsSpace
import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsContent

/-!
# Column sets versus column lists

Any list hitting every possible set of distinct columns gives the
same greatest common divisors. Ordering and repetition are immaterial.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

variable [CommRing R] {A : Table r J R} {d : R} {c : Fin r → J}

theorem distinct (h : minors A c ≠ 0) : Function.Injective c := by
  by_contra no
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp no
  exact h (det_zero_of_column_eq ne (fun k => by simp [eq]))

theorem factor_list {b : Fin r → J} (inj : Function.Injective c)
    (sub : Set.range c ⊆ Set.range b) : ∃ p : Equiv.Perm (Fin r), c = b ∘ p := by
  obtain ⟨f,rfl⟩ := Set.range_subset_range_iff_exists_comp.mp sub
  have hf : Function.Injective f := fun _ _ e => inj (congrArg b e)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),rfl⟩

def Covers (u : I → Fin r → J) :=
  ∀ c : Fin r → J, Function.Injective c → ∃ i, Set.range c ⊆ Set.range (u i)

theorem Covers.dvd {u : I → Fin r → J} (cover : Covers u) :
    (∀ i, d ∣ minors A (u i)) ↔ (∀ j, d ∣ minors A j) := by
  refine ⟨fun h j => ?_,fun h i => h _⟩
  by_cases z : minors A j = 0
  · rw [z]; exact dvd_zero _
  obtain ⟨i,sub⟩ := cover j (distinct z)
  obtain ⟨p,rfl⟩ := factor_list (distinct z) sub
  change d ∣ ((A.submatrix id (u i)).submatrix id p).det
  rw [det_permute']
  exact dvd_mul_of_dvd_right (h i) _

theorem Covers.content {u : I → Fin r → J} (cover : Covers u) :
    Content (minors A ∘ u) d ↔ Content (minors A) d := by
  simp only [Content, Function.comp_apply, cover.dvd]

theorem increasing [LinearOrder J] :
    Covers (fun s : {s : Finset J // s.card = r} =>
      (s.val.orderEmbOfFin s.property : Fin r → J)) := by
  intro c inj
  let s := univ.image c
  have size : s.card = r := by simp [s,card_image_of_injective _ inj]
  refine ⟨⟨s,size⟩,?_⟩
  rw [range_orderEmbOfFin]
  rintro _ ⟨i,rfl⟩
  exact mem_image_of_mem _ (mem_univ i)

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
