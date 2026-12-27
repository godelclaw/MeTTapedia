import Mettapedia.Combinatorics.WitnessRigidity.BranchCountTrail
import Mathlib.Data.Set.Finite.List

/-!
# Finite walk families and two decompositions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BranchCount
open Finset DynamicCover Profile ColourBias TreeBias
open scoped Classical

variable {V : Type*} {m n : ℕ}

variable {G : Net V} {u v w z : V} {l t : List V}

theorem Trail.reach (h : Trail G (u::v::l)) (mem : z ∈ v::l) :
    Cone G u v l.length z := by
  induction l generalizing u v with
  | nil => simp at mem; subst z; exact .here
  | cons w l ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact .here
    exact .next h.enter (ih h.tail m)

theorem Trail.simple (h : Trail G l) (g : Clear G n) (short : l.length ≤ n+2) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons u l ih =>
    refine List.nodup_cons.mpr ⟨?_,ih h.tail (by simp at short; omega)⟩
    cases l with
    | nil => simp
    | cons v l =>
      intro m
      have le : l.length ≤ n := by simpa using short
      exact g u v (G.rev h.step) ((h.reach m).extend le)

variable [Fintype V]

noncomputable def tails (G : Net V) (p : List V) (m : ℕ) :=
  (List.finite_length_le V m).toFinset.filter fun t => t.length = m ∧ Trail G (p++t)

theorem mem_tails {p : List V} : l ∈ tails G p m ↔ l.length = m ∧ Trail G (p++l) := by
  simp only [tails,mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  exact ⟨And.right,fun h => ⟨h.1.le,h⟩⟩

theorem turn :
    tails G [u,v] (m+1) ⊆ (children G u v).biUnion fun w =>
      (tails G [v,w] m).image (List.cons w) := by
  intro l mem
  obtain ⟨size,h⟩ := mem_tails.mp mem
  cases l with
  | nil => simp at size
  | cons w l =>
    exact mem_biUnion.mpr ⟨w,h.enter,mem_image.mpr
      ⟨l,mem_tails.mpr ⟨Nat.succ.inj size,h.tail⟩,rfl⟩⟩

theorem first :
    tails G [v] (m+1) ⊆ (G.adj v).biUnion fun w =>
      (tails G [v,w] m).image (List.cons w) := by
  intro l mem
  obtain ⟨size,h⟩ := mem_tails.mp mem
  cases l with
  | nil => simp at size
  | cons w l =>
    exact mem_biUnion.mpr ⟨w,h.step,mem_image.mpr
      ⟨l,mem_tails.mpr ⟨Nat.succ.inj size,h⟩,rfl⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.BranchCount
