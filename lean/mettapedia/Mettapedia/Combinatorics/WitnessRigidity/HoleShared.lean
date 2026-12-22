import Mettapedia.Combinatorics.WitnessRigidity.HoleSharp

/-!
# One shared detector of squared differences
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {S : Finset (Cube I)} {r : ℕ}

def Shared (S : Finset (Cube I)) (r : ℕ) :=
  ∃ L : Probe I r, ∀ x ∈ S, ∀ y ∈ S, L (mask (changes x y)) = 0 → y = x

theorem Shared.squared (h : Shared S r) : Squared S r := by
  obtain ⟨L,ok⟩ := h
  exact fun x a => ⟨L,ok x a⟩

def swap (T : Finset I) : Equiv.Perm (Cube I) where
  toFun x i := if i ∈ T then !(x i) else x i
  invFun x i := if i ∈ T then !(x i) else x i
  left_inv x := by funext i; by_cases a : i ∈ T <;> simp [a]
  right_inv x := by funext i; by_cases a : i ∈ T <;> simp [a]

theorem swap_changes (T : Finset I) (x : Cube I) : changes x (swap T x) = T := by
  ext i
  by_cases a : i ∈ T <;> simp [changes,swap,a]

/-- Every common map kills the indicator of some nonempty support. -/
theorem lost (big : 1 < Fintype.card I) (small : 2*r < Fintype.card I) (L : Probe I r) :
    ∃ T : Finset I, T ≠ ∅ ∧ L (mask T) = 0 := by
  by_contra! h
  have a : Squared (univ : Finset (Cube I)) r := by
    refine fun x _ => ⟨L,fun y _ e => ?_⟩
    have t : changes x y = ∅ := by_contra (fun n => h _ (nonempty_iff_ne_empty.mpr n) e)
    funext i
    by_contra n
    have l : i ∈ changes x y := mem_filter.mpr ⟨mem_univ _,Ne.symm n⟩
    exact notMem_empty i (t ▸ l)
  have f := (local_iff.mpr a).bound big small
  simp [Cube] at f

theorem Shared.half (h : Shared S r) (big : 1 < Fintype.card I)
    (small : 2*r < Fintype.card I) : 2 * #S ≤ 2 ^ Fintype.card I := by
  obtain ⟨L,ok⟩ := h
  obtain ⟨T,nonzero,zero⟩ := lost big small L
  have d : Disjoint S (S.map (swap T).toEmbedding) := by
    rw [disjoint_left]
    intro y a b
    obtain ⟨x,t,rfl⟩ := mem_map.mp b
    have e : swap T x = x := ok _ t _ a (by rw [swap_changes,zero])
    have eq := swap_changes T x
    rw [e] at eq
    exact nonzero (by simpa [changes] using eq.symm)
  have k := card_le_univ (S ∪ S.map (swap T).toEmbedding)
  rw [card_union_of_disjoint d,card_map] at k
  simpa [Cube,two_mul] using k

end Mettapedia.Combinatorics.WitnessRigidity.Hole
