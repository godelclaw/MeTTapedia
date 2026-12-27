import Mettapedia.Combinatorics.WitnessRigidity.SharpPairsOverlap

/-!
# One spare column and the endpoint with no free rows
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open DisjointCosets

variable [Field K] {n : ℕ} {j : Fin r → Fin n}

theorem endpoint (wide : r < n) (inj : Function.Injective j) (pos : 0 < r) :
    Realized K r j ↔ Cube K r n := by
  rw [equivalence (by simpa)]
  constructor
  · rintro ⟨_,_,B,one,bits,_,each⟩
    refine ⟨B,one pos,bits,fun k hk => ?_⟩
    obtain ⟨p,hp,live⟩ := each k hk
    let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
    change ((B.submatrix id k).submatrix id e).det ≠ 0 at live
    rw [det_permute'] at live
    exact right_ne_zero_of_mul live
  rintro ⟨B,one,bits,all⟩
  exact ⟨le_rfl,inj,B,fun _ => one,bits,fun c hc => all _ (inj.comp hc),
    fun l hl => ⟨id,Function.injective_id,all l hl⟩⟩

theorem pairs {j : Fin r → Fin (r+1)} (inj : Function.Injective j) :
    Realized K a j ↔ a = 0 ∨ (0 < a ∧ a < r ∧ Cube K a r) ∨
      (0 < r ∧ a = r ∧ Cube K r (r+1)) := by
  have wide : r < Fintype.card (Fin (r+1)) := by simp
  by_cases zero : a = 0
  · subst a
    exact iff_of_true ((equivalence wide).mpr (empty K inj)) (.inl rfl)
  have pos := Nat.pos_of_ne_zero zero
  rcases lt_trichotomy a r with lt | eq | gt
  · rw [overlap wide (by rw [Fintype.card_fin]; omega) inj pos]
    simp [pos,lt,lt.ne,zero]
  · subst a
    rw [endpoint (by omega) inj pos]
    simp [pos,zero]
  constructor
  · intro yes
    exact (gt.not_ge ((equivalence wide).mp yes).1).elim
  rintro (e | ⟨_,h,_⟩ | ⟨_,e,_⟩) <;> omega

end Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
