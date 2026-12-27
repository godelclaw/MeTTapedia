import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsSpace
import Mettapedia.Combinatorics.WitnessRigidity.PrimitiveRowsMaximal

/-!
# Replacing rows by constants in arbitrary codimension

One can start with any independent partial replacement. A saturated
one detects all constants by the same set of rows at every pivot.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

variable [Field K] {A B : Table r J (Poly σ K)} {s : Finset (Fin r)}

structure Frame (A : Table r J (Poly σ K)) (s : Finset (Fin r))
    (B : Table r J (Poly σ K)) : Prop where
  full : Large B
  sub : Within B A
  keep : ∀ i ∉ s, B i = A i
  fixed : ∀ i ∈ s, Constant (B i)

def Closed (A : Table r J (Poly σ K)) (s : Finset (Fin r))
    (B : Table r J (Poly σ K)) :=
  ∀ v, Constant v → Member A v → ∀ i ∉ s, ¬Large (B.updateRow i v)

theorem Frame.replace (h : Frame A s B) {v : J → Poly σ K}
    (con : Constant v) (mem : Member A v) {i : Fin r} (big : Large (B.updateRow i v)) :
    Frame A (insert i s) (B.updateRow i v) := by
  refine ⟨big,fun j => ?_,fun j out => ?_,fun j hit => ?_⟩
  · by_cases eq : j = i
    · subst j; rwa [updateRow_self]
    rw [updateRow_ne eq]
    exact h.sub j
  · have ne : j ≠ i := fun e => out (mem_insert.mpr (.inl e))
    rw [updateRow_ne ne]
    exact h.keep j (fun hj => out (mem_insert_of_mem hj))
  · by_cases eq : j = i
    · subst j; rwa [updateRow_self]
    rw [updateRow_ne eq]
    exact h.fixed j ((mem_insert.mp hit).resolve_left eq)

theorem Frame.close (h : Frame A s B) :
    ∃ (t : Finset (Fin r)), ∃ T, s ⊆ t ∧ Frame A t T ∧ Closed A t T := by
  let choices := univ.filter (fun t => s ⊆ t ∧ ∃ T, Frame A t T)
  have ne : choices.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,Subset.rfl,B,h⟩⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image choices Finset.card ne
  obtain ⟨sub,T,f⟩ := (mem_filter.mp ht).2
  refine ⟨t,T,sub,f,fun v con mem i out large => ?_⟩
  have le := maximal (insert i t) (mem_filter.mpr
    ⟨mem_univ _,sub.trans (subset_insert _ _),_,f.replace con mem large⟩)
  rw [card_insert_of_notMem out] at le
  exact Nat.not_succ_le_self _ le

theorem Large.close (big : Large A) :
    ∃ (s : Finset (Fin r)), ∃ B, Frame A s B ∧ Closed A s B := by
  have start : Frame A ∅ A := ⟨big,reflexive _,fun _ _ => rfl,by simp⟩
  obtain ⟨s,B,_,f,h⟩ := start.close
  exact ⟨s,B,f,h⟩

theorem Frame.moves (h : Frame A s B) {v : J → Poly σ K} {e : σ}
    (move : Moves A e v) : Moves B e v := by
  intro i
  by_cases mem : i ∈ s
  · exact ⟨0, by rw [zero_smul,add_zero]; exact (h.fixed i mem).fixed e⟩
  obtain ⟨c,hc⟩ := move i
  refine ⟨c,?_⟩
  change suppress e ∘ B i = _
  rw [h.keep i mem]
  exact hc

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
