import Mettapedia.Combinatorics.WitnessRigidity.CommonItemBoxes

/-!
# A two-player section recovers an ordinary intersection matrix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonItem
open Finset
open scoped Classical

variable {I J U : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  {A : J → I → Letter U → Prop} {t : Finset J}

open BinaryCut MenuSum

def word (D : Finset U) : Letter U := fun b => decide (b ∈ D)
abbrev sets (U : Type*) [Fintype U] := (univ : Finset U).powerset
abbrev Left (U : Type*) [Fintype U] := Offer Unit (sets U)
abbrev Right (U : Type*) [Fintype U] := ↥(sets U) × Unit

def pair (p q : I) (x : Left U) (y : Right U) : Input I U :=
  fun i => if i = p then word x.2.val else if i = q then word y.1.val else full

omit [Fintype I] in
theorem pair_hit {p q : I} (ne : p ≠ q) (x : Left U) (y : Right U) :
    service x y ↔ hit (pair p q x y) := by
  constructor
  · rintro ⟨b,hb,hb',_⟩
    refine ⟨b,fun i => ?_⟩
    simp [pair,ite_apply,word,hb,hb',full]
  rintro ⟨b,h⟩
  refine ⟨b,?_,?_,by trivial⟩
  · simpa [pair,word] using h p
  simpa [pair,word,ne.symm] using h q

omit [Fintype I] in
theorem on_pair {p q : I} (ne : p ≠ q) (x : Left U) (y : Right U) (j : J) :
    On A j (pair p q x y) ↔
    (A j p (word x.2.val) ∧ ∀ i, i ≠ p → i ≠ q → A j i full) ∧ A j q (word y.1.val) := by
  constructor
  · intro h
    exact ⟨⟨by simpa [pair] using h p,fun i a b => by simpa [pair,a,b] using h i⟩,
      by simpa [pair,ne.symm] using h q⟩
  rintro ⟨⟨a,c⟩,b⟩ i
  by_cases hp : i = p
  · subst i; simpa [pair] using a
  by_cases hq : i = q
  · subst i; simpa [pair,hp] using b
  simpa [pair,hp,hq] using c i hp hq

omit [DecidableEq I] [Fintype U] [DecidableEq U] in
theorem live_all (x : Input I U) : Live univ x := by simp [Live]

omit [DecidableEq U] in
theorem section_rank (K : Type*) [Field K] :
    (JointRank.table K (service (P := Unit) (L := sets U) (F := sets U))).rank =
    2 ^ Fintype.card U - 1 := by
  classical
  rw [service_rank K (fun _ _ _ _ => mem_powerset.mpr (subset_univ _)) (Subset.refl _)]
  simp [Message]

end Mettapedia.Combinatorics.WitnessRigidity.CommonItem
