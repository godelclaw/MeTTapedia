import Mettapedia.Combinatorics.WitnessRigidity.ReachableRowsBinary
import Mathlib.Data.Set.Card

/-!
# A finite laminar union preserves indicator membership

Duplicate members and empty sets need no special ordering.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

variable [Field K] {V : Submodule K (I → K)} {P Q : Set I}

def covered (L : σ → Set I) (t : Finset σ) := {i | ∃ e ∈ t, i ∈ L e}

theorem union_flag (K : Type*) [Field K] (dis : Disjoint P Q) :
    flag K (P ∪ Q) = flag K P + flag K Q := by
  funext i
  by_cases hp : i ∈ P
  · have hq := Set.disjoint_left.mp dis hp
    simp [flag,hp,hq]
  simp [flag,hp]

theorem diff_flag (K : Type*) [Field K] (sub : Q ⊆ P) :
    flag K P - flag K (P \ Q) = flag K Q := by
  funext i
  by_cases hq : i ∈ Q
  · simp [flag,hq,sub hq]
  simp [flag,hq]

theorem union_mem [Finite I] (L : σ → Set I) (t : Finset σ)
    (nest : ∀ i ∈ t, ∀ j ∈ t, Disjoint (L i) (L j) ∨ L i ⊆ L j ∨ L j ⊆ L i)
    (inside : ∀ i ∈ t, flag K (L i) ∈ V) :
    flag K (covered L t) ∈ V := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases ne : t.Nonempty
    · obtain ⟨i,hi,maximal⟩ := exists_max_image t (fun i => (L i).ncard) ne
      let u := t.filter (fun j => ¬L j ⊆ L i)
      have sub : u ⊆ t := filter_subset _ _
      have proper : u ⊂ t := (ssubset_iff_of_subset sub).mpr ⟨i,hi,by simp [u]⟩
      have dis : Disjoint (L i) (covered L u) := by
        apply Set.disjoint_left.mpr
        rintro x h ⟨j,hj,hx⟩
        have no := (mem_filter.mp hj).2
        rcases nest i hi j (sub hj) with sep | le | le
        · exact Set.disjoint_left.mp sep h hx
        · have lt := Set.ncard_lt_ncard (show L i ⊂ L j from ⟨le,no⟩)
          exact (maximal j (sub hj)).not_gt lt
        · exact no le
      have eq : covered L t = L i ∪ covered L u := by
        ext x
        constructor
        · rintro ⟨j,hj,hx⟩
          by_cases h : L j ⊆ L i
          · exact .inl (h hx)
          exact .inr ⟨j,mem_filter.mpr ⟨hj,h⟩,hx⟩
        · rintro (hx | ⟨j,hj,hx⟩)
          · exact ⟨i,hi,hx⟩
          exact ⟨j,sub hj,hx⟩
      rw [eq,union_flag K dis]
      exact V.add_mem (inside i hi) (ih u proper
        (fun a ha b hb => nest a (sub ha) b (sub hb)) (fun a ha => inside a (sub ha)))
    have eq : flag K (covered L t) = 0 := by
      funext i
      simp [flag,covered,not_nonempty_iff_eq_empty.mp ne]
    rw [eq]
    exact V.zero_mem

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
