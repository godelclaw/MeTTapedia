import Mettapedia.Combinatorics.WitnessRigidity.CrossExchangeSupport

/-!
# Exchanging a retained row preserves every exponent set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossExchange
open Finset Matrix MvPolynomial PrimitiveRows WideMinors ReachableRows TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {A B : Table r J (Poly σ K)} {s : Finset (Fin r)} {i k : Fin r}

theorem update_sub (f : Frame A s B) (i k : Fin r) : Within (B.updateRow k (A i)) A := by
  intro l
  by_cases eq : l = k
  · subst l; rw [updateRow_self]; exact WideMinors.reflexive _ _
  rw [updateRow_ne eq]
  exact f.sub l

theorem update_dirs (f : Frame A s B) (dirs : Directions A) (i k : Fin r) :
    Directions (B.updateRow k (A i)) := by
  intro e
  obtain ⟨v,hv,m⟩ := dirs e
  refine ⟨v,hv,fun l => ?_⟩
  rw [map_updateRow]
  by_cases eq : l = k
  · subst l
    obtain ⟨d,hd⟩ := m i
    exact ⟨d,by rw [updateRow_self,updateRow_self]; exact hd⟩
  obtain ⟨d,hd⟩ := f.moves m l
  exact ⟨d,by rw [updateRow_ne eq,updateRow_ne eq]; exact hd⟩

theorem support [Fintype J] {τ : Type*} (φ : Poly σ K →+* Poly τ K)
    (big : Large A) (f : Frame A s B) (sat : Closed A s B) (dirs : Directions A)
    (hk : k ∉ s) (large : Large (B.updateRow k (A i))) (j : Fin r → J) :
    (minors ((B.updateRow k (A i)).map φ) j).support = (minors (B.map φ) j).support := by
  have sub := update_sub f i k
  have sub' : Within (B.updateRow k (A i)) B :=
    fun l => (f.sub.same big f.full).mp (sub l)
  have fixed (l) (hl : l ∈ s) : Constant (B.updateRow k (A i) l) := by
    rw [updateRow_ne (show l ≠ k from fun e => hk (e ▸ hl))]
    exact f.fixed l hl
  have prim := primitive big sub large (update_dirs f dirs i k) fixed (sat.count big f)
  exact equal φ sub' f.full large (sat.primitive big f dirs) prim j

end Mettapedia.Combinatorics.WitnessRigidity.CrossExchange
