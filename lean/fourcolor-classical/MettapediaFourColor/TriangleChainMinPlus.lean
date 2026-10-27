import MettapediaFourColor.TriangleChainTransfer
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Minimum-cost composition through one triangle

The saturated minimum over all twelve intermediate pairs and four fresh
colours computes the matrix interpreted by `TriangleChainTransfer`.
Values zero and one are exact; two includes larger costs and unreachable
pairs. Nonnegative local costs make that identification safe under every
subsequent composition.

This proves the finite-table recurrence, not a successful Kempe strategy.
-/

namespace FourColor.TriangleChainMinPlus

open Color TriangleChainTransfer

abbrev Table := Pair → Pair → Fin 3

def candidate (left : Bool) (allowed : Finset Color) (old : Table)
    (a b : Pair) (z : Pair × Color) : Fin 3 :=
  if z.2 ≠ z.1.val.1 ∧ z.2 ≠ z.1.val.2 ∧ b.val = advance left z.1.val z.2 then
    ⟨min 2 ((old a z.1).val + penalty allowed z.2), by omega⟩
  else 2

/-- Min-plus composition, with costs saturated at two. -/
def step (left : Bool) (allowed : Finset Color) (old : Table) : Table :=
  fun a b => Finset.univ.inf (candidate left allowed old a b)

theorem matrix_le_cost (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) {n : ℕ} (h : Transfer turns allowed a b n) :
    (matrix turns allowed a b).val ≤ n := by
  by_cases hn : 2 ≤ n
  · exact le_trans (Nat.le_of_lt_succ (matrix turns allowed a b).isLt) hn
  have cases : n = 0 ∨ n = 1 := by omega
  rcases cases with rfl | rfl
  · have zero := (matrix_zero turns allowed a b).mpr h
    simp only [zero, Fin.val_zero]
    exact Nat.zero_le _
  · by_cases h0 : Transfer turns allowed a b 0
    · simp [matrix, h0]
    · simp [matrix, h0, h]

theorem matrix_attained (turns : List Bool) (allowed : Vertex turns → Finset Color)
    (a b : Pair) (h : (matrix turns allowed a b).val < 2) :
    Transfer turns allowed a b (matrix turns allowed a b).val := by
  by_cases h0 : Transfer turns allowed a b 0
  · simp [matrix, h0]
  by_cases h1 : Transfer turns allowed a b 1
  · simp [matrix, h0, h1]
  simp [matrix, h0, h1] at h

/-- The actual colouring matrix is exactly one finite min-plus step. -/
theorem matrix_cons (left : Bool) (turns : List Bool)
    (allowed : Vertex (left :: turns) → Finset Color) (a b : Pair) :
    matrix (left :: turns) allowed a b =
      step left (allowed none) (matrix turns (fun v => allowed (some v))) a b := by
  let old := matrix turns (fun v => allowed (some v))
  let out := step left (allowed none) old a b
  change matrix (left :: turns) allowed a b = out
  apply Fin.ext
  apply Nat.le_antisymm
  · by_cases hlarge : 2 ≤ out.val
    · exact le_trans (Nat.le_of_lt_succ (matrix (left :: turns) allowed a b).isLt) hlarge
    have small : out.val < 2 := by omega
    have witness := Finset.inf_mem_of_nonempty
      (s := (Finset.univ : Finset (Pair × Color)))
      (f := candidate left (allowed none) old a b)
      (by exact ⟨(a, c0), Finset.mem_univ _⟩)
    obtain ⟨z, _, heq⟩ := witness
    change candidate left (allowed none) old a b z = out at heq
    have good : z.2 ≠ z.1.val.1 ∧ z.2 ≠ z.1.val.2 ∧
        b.val = advance left z.1.val z.2 := by
      by_contra bad
      have eq : out = 2 := by simpa [candidate, bad] using heq.symm
      have : out.val = 2 := congrArg Fin.val eq
      omega
    have values : min 2 ((old a z.1).val + penalty (allowed none) z.2) = out.val := by
      simpa only [candidate, ite_eq_left good] using congrArg Fin.val heq
    have oldsmall : (old a z.1).val < 2 := by omega
    have prior := matrix_attained turns (fun v => allowed (some v)) a z.1 oldsmall
    have transfer : Transfer (left :: turns) allowed a b out.val :=
      ⟨z.1, old a z.1, z.2, prior, good.1, good.2.1, good.2.2, values.symm⟩
    exact matrix_le_cost _ _ _ _ transfer
  · by_cases hlarge : 2 ≤ (matrix (left :: turns) allowed a b).val
    · exact le_trans (Nat.le_of_lt_succ out.isLt) hlarge
    have small : (matrix (left :: turns) allowed a b).val < 2 := by omega
    obtain ⟨middle, oldCost, fresh, prior, fresh0, fresh1, target, total⟩ :=
      matrix_attained (left :: turns) allowed a b small
    have oldle : (old a middle).val ≤ oldCost.val := matrix_le_cost _ _ _ _ prior
    have good : fresh ≠ middle.val.1 ∧ fresh ≠ middle.val.2 ∧
        b.val = advance left middle.val fresh := ⟨fresh0, fresh1, target⟩
    have below : out ≤ candidate left (allowed none) old a b (middle, fresh) :=
      Finset.inf_le (Finset.mem_univ _)
    have belowVal := below
    change out.val ≤ (candidate left (allowed none) old a b (middle, fresh)).val at belowVal
    simp only [candidate, ite_eq_left good] at belowVal
    omega

/-- A table recurrence that only consults the preceding finite matrix. -/
def dynamic : (turns : List Bool) → (Vertex turns → Finset Color) → Table
  | [], allowed => matrix [] allowed
  | left :: turns, allowed =>
      step left (allowed none) (dynamic turns (fun v => allowed (some v)))

theorem dynamic_eq_matrix (turns : List Bool) (allowed : Vertex turns → Finset Color) :
    dynamic turns allowed = matrix turns allowed := by
  induction turns with
  | nil => rfl
  | cons left turns ih =>
      funext a b
      simp only [dynamic, ih]
      exact (matrix_cons left turns allowed a b).symm

/-- A zero entry computed by finite composition supplies both complete caps. -/
theorem dynamic_reconstruct_caps (turns : List Bool)
    (allowed : Option (Option (Vertex turns)) → Finset Color) (a b : Pair)
    (zero : dynamic turns (fun v => allowed (some (some v))) a b = 0)
    (first last : Color) (first_allowed : first ∈ allowed (some none))
    (last_allowed : last ∈ allowed none)
    (first0 : first ≠ a.val.1) (first1 : first ≠ a.val.2)
    (last0 : last ≠ b.val.1) (last1 : last ≠ b.val.2) :
    ∃ c : (capped turns).Coloring Color,
      c (some none) = first ∧ c none = last ∧ ∀ v, c v ∈ allowed v := by
  rw [dynamic_eq_matrix] at zero
  exact matrix_reconstruct_caps turns allowed a b zero first last
    first_allowed last_allowed first0 first1 last0 last1

/-! The executable cache is one flat array of 144 entries. The twelve
pair names are shared by its decoder and every composition step. -/

def pairAt (i : Fin 12) : Pair :=
  ⟨(![(c0,c1), (c0,c2), (c0,c3), (c1,c0), (c1,c2), (c1,c3),
      (c2,c0), (c2,c1), (c2,c3), (c3,c0), (c3,c1), (c3,c2)] :
      Fin 12 → Color × Color) i, by fin_cases i <;> decide⟩

def pairIndex (p : Pair) : Fin 12 :=
  match p.val with
  | (c0,c1) => 0 | (c0,c2) => 1 | (c0,c3) => 2
  | (c1,c0) => 3 | (c1,c2) => 4 | (c1,c3) => 5
  | (c2,c0) => 6 | (c2,c1) => 7 | (c2,c3) => 8
  | (c3,c0) => 9 | (c3,c1) => 10 | (c3,c2) => 11
  | _ => 0

theorem pairAt_index (p : Pair) : pairAt (pairIndex p) = p := by
  rcases p with ⟨⟨a, b⟩, different⟩
  cases a <;> cases b <;> try contradiction
  all_goals rfl

abbrev Cache := Vector (Fin 3) 144

def pack (table : Table) : Cache :=
  Vector.ofFn fun i => table (pairAt ⟨i.val / 12, by omega⟩)
    (pairAt ⟨i.val % 12, by omega⟩)

def read (table : Cache) : Table := fun a b =>
  table[12 * (pairIndex a).val + (pairIndex b).val]'(by
    have := (pairIndex a).isLt
    have := (pairIndex b).isLt
    omega)

theorem read_pack (table : Table) : read (pack table) = table := by
  funext a b
  simp only [read, pack, Vector.getElem_ofFn]
  have ha : (⟨(12 * (pairIndex a).val + (pairIndex b).val) / 12,
      by have := (pairIndex a).isLt; have := (pairIndex b).isLt; omega⟩ : Fin 12) =
      pairIndex a := by
    apply Fin.ext
    have := (pairIndex b).isLt
    dsimp
    omega
  have hb : (⟨(12 * (pairIndex a).val + (pairIndex b).val) % 12,
      by omega⟩ : Fin 12) = pairIndex b := by
    apply Fin.ext
    have := (pairIndex b).isLt
    dsimp
    omega
  rw [ha, hb, pairAt_index, pairAt_index]

/-- Each preceding matrix is materialized once, before the next cell. -/
def cached : (turns : List Bool) → (Vertex turns → Finset Color) → Cache
  | [], allowed => pack (matrix [] allowed)
  | left :: turns, allowed =>
      let previous := cached turns (fun v => allowed (some v))
      pack (step left (allowed none) (read previous))

theorem read_cached (turns : List Bool) (allowed : Vertex turns → Finset Color) :
    read (cached turns allowed) = matrix turns allowed := by
  induction turns with
  | nil => exact read_pack _
  | cons left turns ih =>
      simp only [cached, read_pack, ih]
      funext a b
      exact (matrix_cons left turns allowed a b).symm

/-- The decoded finite cache reconstructs one whole field and both caps. -/
theorem cached_reconstruct_caps (turns : List Bool)
    (allowed : Option (Option (Vertex turns)) → Finset Color) (a b : Pair)
    (zero : read (cached turns (fun v => allowed (some (some v)))) a b = 0)
    (first last : Color) (first_allowed : first ∈ allowed (some none))
    (last_allowed : last ∈ allowed none)
    (first0 : first ≠ a.val.1) (first1 : first ≠ a.val.2)
    (last0 : last ≠ b.val.1) (last1 : last ≠ b.val.2) :
    ∃ c : (capped turns).Coloring Color,
      c (some none) = first ∧ c none = last ∧ ∀ v, c v ∈ allowed v := by
  rw [read_cached] at zero
  exact matrix_reconstruct_caps turns allowed a b zero first last
    first_allowed last_allowed first0 first1 last0 last1

end FourColor.TriangleChainMinPlus
