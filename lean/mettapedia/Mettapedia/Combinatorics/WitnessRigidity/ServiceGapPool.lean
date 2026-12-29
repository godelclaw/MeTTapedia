import Mettapedia.Combinatorics.WitnessRigidity.ServiceGapFrame

/-!
# Integer weights on potential responses for a product upper certificate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
open Finset Service SpliceMasks ServiceChoice
open scoped Classical BigOperators

noncomputable section


abbrev Pool := Word × Word

def digit (p : Pool) (i : Fin 3) : ℕ := 3 * (p.1 i).val + (p.2 i).val

/-- Each ordered pool in a permutation class gets the displayed weight.
The base-four key records multiplicities of its three digits. -/
def tokens (p : Pool) : ℕ :=
  match 4^(digit p 0) + 4^(digit p 1) + 4^(digit p 2) with
  | 33 => 12
  | 1089 => 11
  | 66561 => 28
  | 69633 => 40
  | 32769 => 36
  | 131073 => 60
  | 1044 => 15
  | 65556 => 33
  | 324 => 36
  | 4164 => 12
  | 1284 => 28
  | 65796 => 30
  | 5124 => 1
  | 66564 => 64
  | 69636 => 20
  | 16416 => 18
  | 16656 => 9
  | 17424 => 2
  | 66576 => 34
  | 4224 => 16
  | 5184 => 33
  | 17472 => 51
  | 66624 => 104
  | 20544 => 24
  | 81984 => 20
  | 1536 => 68
  | 5376 => 56
  | 69888 => 104
  | 33024 => 80
  | 82176 => 88
  | 3072 => 300
  | 82944 => 129
  | 135168 => 168
  | _ => 0

def fits (t : Tile) (p : Pool) :=
  ∀ i, (if (t i).1 then p.2 i else p.1 i) = (t i).2

def fill (t : Tile) (x : Word) : Pool :=
  (fun i => if (t i).1 then x i else (t i).2,
   fun i => if (t i).1 then (t i).2 else x i)

def rest (t : Tile) (p : Pool) : Word :=
  fun i => if (t i).1 then p.1 i else p.2 i

theorem fits_fill (t : Tile) (x : Word) : fits t (fill t x) := by
  intro i
  cases h : (t i).1 <;> simp [fill,h]

theorem rest_fill (t : Tile) (x : Word) : rest t (fill t x) = x := by
  funext i
  cases h : (t i).1 <;> simp [rest,fill,h]

theorem fill_rest {t : Tile} {p : Pool} (h : fits t p) : fill t (rest t p) = p := by
  apply Prod.ext <;> funext i <;> cases e : (t i).1 <;> simp [fill,rest,e]
  all_goals simpa [e] using (h i).symm

theorem separate {s t : Tile} (ha : apart s t) (p : Pool) (hs : fits s p) (ht : fits t p) :
    False := by
  obtain ⟨i,hi,he⟩ := ha
  have hh := hs i
  rw [hi,ht i] at hh
  exact he hh.symm

def contribution (t : Tile) := fold fun x => tokens (fill t x)

theorem contribution_sum (t : Tile) :
    ∑ p, (if fits t p then (tokens p : ℚ) else 0) = (contribution t : ℚ) := by
  rw [← sum_filter,contribution,← fold_eq]
  symm
  apply sum_bij' (fun x _ => fill t x) (fun p _ => rest t p)
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,fits_fill _ _⟩
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => rest_fill _ _
  · exact fun _ hp => fill_rest (mem_filter.mp hp).2
  exact fun _ _ => rfl

theorem token_total : ∑ p, (tokens p : ℚ) = 7506 := by
  rw [Fintype.sum_prod_type]
  simp_rw [fold_eq]
  exact_mod_cast (show fold (fun x => fold (fun y => tokens (x,y))) = 7506 by decide)

end

end Mettapedia.Combinatorics.WitnessRigidity.ServiceGap
