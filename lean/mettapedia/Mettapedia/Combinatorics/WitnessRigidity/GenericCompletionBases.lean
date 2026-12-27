import Mettapedia.Combinatorics.WitnessRigidity.GenericCompletionUnused

/-!
# Column bases of the fixed rows

An injection contributes exactly when the unused columns form a
basis on the fixed rows. Every column list here has ordered positions,
even if the underlying column type has no order.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
open Finset Matrix MvPolynomial PrimitiveRows WideMinors
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {s : Finset (Fin r)} {j : Fin r → J}
 {D : Table r J K}

/-- Independence on a set of positions, stated without choosing an ordering. -/
def FreeOn (s : Finset (Fin r)) (D : Table r J K) (j : Fin r → J) (x : Finset (Fin r)) :=
  ∀ v : Fin r → K, (∀ i ∈ s, ∑ k, D i (j k) * v k = 0) →
    (∀ k ∉ x, v k = 0) → v = 0

theorem unused (hj : Function.Injective j) (u : Places s) :
    (sample D j u).det ≠ 0 ↔ FreeOn s D j (vacant u) := by
  simp only [nonsingular,sample_kernel hj,FreeOn]
  constructor
  · intro h v eq z
    refine h v ⟨eq,fun i => z _ ?_⟩
    exact fun mem => (mem_vacant u _).mp mem i rfl
  rintro h v ⟨eq,z⟩
  apply h v eq
  intro k out
  rw [mem_vacant] at out
  push Not at out
  obtain ⟨i,rfl⟩ := out
  exact z i

theorem assignment (hj : Function.Injective j) (u : Places s) :
    eval (select K j u) (minors (hybrid s D) j) ≠ 0 ↔ FreeOn s D j (vacant u) := by
  rw [minors,RingHom.map_det]
  exact unused hj u

theorem free_iff (e : s ≃ Fin a) (B : Table a J K) (h : ∀ i : s, D i.val = B (e i))
    {c : Fin a → Fin r} (inj : Function.Injective c) :
    FreeOn s D j (univ.image c) ↔ minors B (j ∘ c) ≠ 0 := by
  rw [minors,nonsingular]
  have sum (v : Fin r → K) (out : ∀ k ∉ univ.image c, v k = 0) (i : s) :
      ((B.submatrix id (j ∘ c)) *ᵥ (v ∘ c)) (e i) = ∑ k, D i.val (j k) * v k := by
    refine Fintype.sum_of_injective c inj _ _ ?_ ?_
    · intro k hk
      rw [out k (by simpa using hk),mul_zero]
    · intro l
      simp [h i]
  constructor
  · intro free w z
    let v := Function.extend c w (0 : Fin r → K)
    have vc : v ∘ c = w := funext (inj.extend_apply w _)
    have out (k) (hk : k ∉ univ.image c) : v k = 0 :=
      Function.extend_apply' _ _ _ (by simpa using hk)
    have eq (i) (hi : i ∈ s) : ∑ k, D i (j k) * v k = 0 := by
      have hh := sum v out ⟨i,hi⟩
      rw [vc,z] at hh
      exact hh.symm
    rw [← vc, free v eq out]
    rfl
  intro nonsing v eq out
  have z : v ∘ c = 0 := by
    apply nonsing
    funext l
    obtain ⟨i,rfl⟩ := e.surjective l
    exact (sum v out i).trans (eq i.val i.property)
  funext k
  by_cases hk : k ∈ univ.image c
  · obtain ⟨l,_,rfl⟩ := mem_image.mp hk
    exact congrFun z l
  exact out k hk

end Mettapedia.Combinatorics.WitnessRigidity.GenericCompletion
