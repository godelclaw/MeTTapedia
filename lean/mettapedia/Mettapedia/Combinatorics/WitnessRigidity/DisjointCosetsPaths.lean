import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsChildren
import Mettapedia.Combinatorics.WitnessRigidity.DisjointCosetsDiagonal

/-!
# A restriction bound from disjoint residual sets

If each row sees a different path in each selected column then
some nonzero column indicator is supported on at most the number
of coordinates needed to detect reachable row directions.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
open Finset Matrix MvPolynomial PrimitiveRows WideMinors TightWeights ReachableRows
open scoped Classical

variable {r : ℕ} {σ K H I J : Type*}

open LaminarMinors

variable [Fintype σ] {U : σ → Set (I × J)}
  {L : σ → Set I} {R : σ → Set J} {e : σ}

variable [Finite I] [Finite J] [Field K] [CharZero K]
  {V : Submodule K (I → K)} {D : Type*} [Fintype D]

omit [Finite J] in
theorem path_bound (rect : ∀ k, U k = L k ×ˢ R k) (lam : Laminar U)
    (one : 1 ∈ V) (out : flag K (L e) ∉ V)
    (below : ∀ k, U k ⊂ U e → (U k).Nonempty → flag K (L k) ∈ V)
    (f : D → I) (sees : ∀ v ∈ V, (∀ j, v (f j) = 0) → v = 0)
    (j : Fin r → J) (dist : ∀ i, Function.Injective (fun l => through U (i,j l))) :
    (univ.filter (fun l => j l ∈ R e)).card ≤ Fintype.card D := by
  let t := univ.filter (fun l => j l ∈ R e)
  by_cases ne : t.Nonempty
  · let S := fun k : t => rest U L R e (j k.val)
    have mem (k : t) : j k.val ∈ R e := (mem_filter.mp k.property).2
    have apart (a b : t) (h : a ≠ b) : Disjoint (S a) (S b) := by
      apply Set.disjoint_left.mpr
      intro i ha hb
      exact h (Subtype.ext (dist i (same_path rect lam (mem a) (mem b) ha hb)))
    have eq (k : t) : flag K (L e) - flag K (S k) ∈ V :=
      remainder rect lam below _
    have nz : (Fintype.card t : K) ≠ 0 := by
      rw [Nat.cast_ne_zero,Fintype.card_coe]
      exact card_ne_zero.mpr ne
    simpa only [Fintype.card_coe] using projected f one out eq apart nz sees
  change t.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

theorem sparse (rect : ∀ k, U k = L k ×ˢ R k) (lam : Laminar U)
    (one : 1 ∈ V) (bad : ∃ k, U k ≠ ∅ ∧ flag K (L k) ∉ V)
    (f : D → I) (sees : ∀ v ∈ V, (∀ j, v (f j) = 0) → v = 0)
    (j : Fin r → J) (dist : ∀ i, Function.Injective (fun l => through U (i,j l))) :
    ∃ k, flag K (L k) ∉ V ∧ flag K (R k) ≠ 0 ∧
      (univ.filter (fun l => j l ∈ R k)).card ≤ Fintype.card D := by
  obtain ⟨k,ne,out,below⟩ := minimal bad
  refine ⟨k,out,?_,path_bound rect lam one out below f sees j dist⟩
  rw [rect] at ne
  obtain ⟨⟨i,l⟩,_,hl⟩ := ne
  intro zero
  have eq := congrFun zero l
  simp [flag, show l ∈ R k from hl] at eq

end Mettapedia.Combinatorics.WitnessRigidity.DisjointCosets
