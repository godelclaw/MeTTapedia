import Mettapedia.Combinatorics.WitnessRigidity.ArrayWidthTwo

/-!
# Four different binary pairs have zero sum in characteristic two
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
open Finset Matrix WideMinors GenericCompletion SharpPairs DisjointCosets ReachableRows BooleanEndpoint
open scoped Classical

variable {K J : Type*} {r a n : ℕ}

variable [Field K] {B : Table a J K} {j : Fin (a+1) → J} {x y : J}

theorem collision (two : (2:K) = 0) (large : 4 ≤ n) {f g : Fin n → K}
    (bf : binary f) (bg : binary g) (nonzero : ∑ i, f i ≠ 0) :
    ¬Function.Injective (fun i => (f i,g i)) := by
  intro inj
  let code := fun i => (decide (f i = 1), decide (g i = 1))
  let value := fun b : Bool => if b then (1:K) else 0
  have left (i) : f i = value (code i).1 := by
    rcases bf i with h | h <;> simp [h,code,value]
  have right (i) : g i = value (code i).2 := by
    rcases bg i with h | h <;> simp [h,code,value]
  have hc : Function.Injective code := by
    intro i k eq
    apply inj
    dsimp only
    rw [left i,right i,eq,← left,← right]
  have bij : Function.Bijective code := by
    apply (Fintype.bijective_iff_injective_and_card code).mpr
    have le := Fintype.card_le_of_injective code hc
    exact ⟨hc,le_antisymm le (by simpa)⟩
  let e := Equiv.ofBijective code bij
  apply nonzero
  rw [Fintype.sum_equiv e f (fun p => value p.1) left]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  simp [value,one_add_one_eq_two,two]

theorem outside (two : (2:K) = 0) (large : 3 ≤ a) (bits : ∀ i, binary (B i))
    (span : Spans B (a+1)) (loc : Local B j) (inj : Function.Injective j)
    (hx : x ∉ Set.range j) (hy : y ∉ Set.range j) (nonzero : ∑ i, B i x ≠ 0) : x = y := by
  have bit (z) : binary (fun i => extended B i z) := by
    intro i
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ i => exact bits i z
  by_contra ne
  exact collision two (by omega) (bit x) (bit y)
    (by simpa [extended,Fin.sum_univ_succ] using nonzero)
    (injective span loc inj hx hy ne)

end Mettapedia.Combinatorics.WitnessRigidity.ArrayWidth
