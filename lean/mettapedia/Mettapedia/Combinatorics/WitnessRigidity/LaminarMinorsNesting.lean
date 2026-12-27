import Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsPaths

/-!
# From laminar sets to ancestor paths

An arbitrary enumeration breaks ties between identical nonempty sets.
Empty sets can remain isolated. Every point belongs to a path of sets.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K R I : Type*}

def Laminar (U : σ → Set I) :=
  ∀ i j, Disjoint (U i) (U j) ∨ U i ⊆ U j ∨ U j ⊆ U i

variable [Fintype σ] {U : σ → Set I} {i j k : σ}

noncomputable def ancestors (U : σ → Set I) (j : σ) :=
  univ.filter (fun i => (U j).Nonempty ∧ U j ⊆ U i ∧
    (U i = U j → Fintype.equivFin σ i < Fintype.equivFin σ j))

noncomputable def through (U : σ → Set I) (x : I) := univ.filter (fun i => x ∈ U i)

theorem above_iff : i ∈ ancestors U j ↔ (U j).Nonempty ∧ U j ⊆ U i ∧
    (U i = U j → Fintype.equivFin σ i < Fintype.equivFin σ j) := by
  simp [ancestors]

theorem through_iff {x : I} : i ∈ through U x ↔ x ∈ U i := by simp [through]

theorem outside (U : σ → Set I) (i : σ) : i ∉ ancestors U i :=
  fun h => (lt_irrefl _) ((above_iff.mp h).2.2 rfl)

theorem nested (i j : σ) (h : i ∈ ancestors U j) : ancestors U i ⊆ ancestors U j := by
  obtain ⟨ne,sub,lt⟩ := above_iff.mp h
  intro k hk
  obtain ⟨_,sub',lt'⟩ := above_iff.mp hk
  apply above_iff.mpr
  refine ⟨ne,sub.trans sub',fun eq => ?_⟩
  have same := Set.Subset.antisymm (sub'.trans eq.subset) sub
  exact lt_trans (lt' (eq.trans same.symm)) (lt same)

theorem Laminar.compare (h : Laminar U) {x : I} (xi : x ∈ U i) (xj : x ∈ U j)
    (ne : i ≠ j) : i ∈ ancestors U j ∨ j ∈ ancestors U i := by
  by_cases eq : U i = U j
  · have e := (Fintype.equivFin σ).injective.ne ne
    rcases lt_or_gt_of_ne e with lt | lt
    · exact .inl (above_iff.mpr ⟨⟨x,xj⟩,eq.symm.subset,fun _ => lt⟩)
    · exact .inr (above_iff.mpr ⟨⟨x,xi⟩,eq.subset,fun _ => lt⟩)
  rcases h i j with dis | sub | sub
  · exact False.elim (Set.disjoint_left.mp dis xi xj)
  · exact .inr (above_iff.mpr ⟨⟨x,xi⟩,sub,fun e => (eq e.symm).elim⟩)
  · exact .inl (above_iff.mpr ⟨⟨x,xj⟩,sub,fun e => (eq e).elim⟩)

theorem Laminar.forest (h : Laminar U) : Forest (ancestors U) := by
  intro i
  refine ⟨path_of_chain nested (outside U) (fun j => nested j i) ?_,outside U i⟩
  intro j hj k hk ne
  obtain ⟨⟨x,hx⟩,sub,_⟩ := above_iff.mp hj
  exact h.compare (sub hx) ((above_iff.mp hk).2.1 hx) ne

theorem Laminar.path (h : Laminar U) (x : I) :
    Path (ancestors U) (through U x) := by
  apply path_of_chain nested (outside U)
  · exact fun _ hi _ hj => through_iff.mpr ((above_iff.mp hj).2.1 (through_iff.mp hi))
  exact fun _ hi _ hj => h.compare (through_iff.mp hi) (through_iff.mp hj)

end Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
