import Mettapedia.Combinatorics.WitnessRigidity.IsolationWindow
import Mettapedia.Combinatorics.WitnessRigidity.IsolationBlocks

/-!
# Small filters covering the witness space simultaneously
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection LabelCover
open scoped Classical

noncomputable section

variable {I Y K L : Type*} {G : I → I → Prop} {side : I → Bool}
variable {F : K → Finset Y} {T : I → Finset L} {d : Y}

theorem partition [Fintype K] [Fintype Y] {m : ℕ}
    (h : Fintype.card Y ≤ Fintype.card K * m) :
    ∃ F : K → Finset Y, PartitionCover F m := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Y ≤ Fintype.card (K × Fin m) by
      rwa [Fintype.card_prod,Fintype.card_fin])
  let F (k : K) := univ.filter (fun y => (e y).1 = k)
  refine ⟨F,fun d => ⟨(e d).1,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,?_⟩
  intro k
  let f (z : ↥(F k)) := (e z.val).2
  have he (z : ↥(F k)) : (e z.val).1 = k := (mem_filter.mp z.property).2
  have hi : Function.Injective f := by
    intro x y heq
    exact Subtype.ext (e.injective (Prod.ext ((he x).trans (he y).symm) heq))
  have hc := Fintype.card_le_of_injective f hi
  rwa [Fintype.card_coe,Fintype.card_fin] at hc

/-- All restrictions fixing the same coordinates are affine. -/
theorem affine_partition [Fintype Y] {a b : ℕ} (h : Fintype.card Y = a + b) :
    ∃ F : Bits (Fin a) → Finset (Bits Y), (∀ k, Affine (F k)) ∧ PartitionCover F (2^b) := by
  let e : (Fin a ⊕ Fin b) ≃ Y := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,h])
  let u (k : Bits (Fin a)) : Window Y a := fun i => some (e (.inl i), k i)
  let F (k : Bits (Fin a)) := inside (u k)
  have he (k : Bits (Fin a)) (y : Bits Y) : y ∈ F k ↔ ∀ i, y (e (.inl i)) = k i := by
    simp [F,mem_inside,holds,u]
  refine ⟨F,fun _ => affine_inside _,fun y => ⟨_,(he (fun i => y (e (.inl i))) y).mpr
    (fun _ => rfl)⟩,?_⟩
  intro k
  let f (z : ↥(F k)) : Bits (Fin b) := fun i => z.val (e (.inr i))
  have hi : Function.Injective f := by
    intro x y hx
    apply Subtype.ext
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl i => exact ((he _ _).mp x.property i).trans ((he _ _).mp y.property i).symm
    | inr i => exact congrFun hx i
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe] at hc
  exact hc.trans (by simp [Bits])

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
