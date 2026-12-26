import Mettapedia.Combinatorics.WitnessRigidity.ColourCut

/-!
# Many three-colour tests at once

A pair of bit planes specifies one colour at each bit position. The
first plane takes precedence. Thus every pair of planes denotes legal
colours. Selecting one left word and pairing it with all right words
uses the same edge test as an ordinary list of whole assignments.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut
open DynamicCover Matrix

variable {V : Type*}

abbrev Planes (V : Type*) := V → ℕ × ℕ
abbrev Edges (V : Type*) := List (V × V)

def colour (a b : Bool) : Colour := if a then 0 else if b then 1 else 2

def read (T : Planes V) (i : ℕ) (v : V) :=
  colour ((T v).1.testBit i) ((T v).2.testBit i)

def adj (E : Edges V) (u v : V) := (u,v) ∈ E

def diff (base : ℕ) (p q : ℕ × ℕ) :=
  (p.1 ^^^ q.1) ||| ((p.2 ^^^ q.2) &&& (base ^^^ p.1))

def valid (base : ℕ) (T : Planes V) : Edges V → ℕ
  | [] => base
  | (u,v) :: E => diff base (T u) (T v) &&& valid base T E

def constant (base i : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (if p.1.testBit i then base else 0, if p.2.testBit i then base else 0)

def mix (base : ℕ) (s : V → Bool) (L R : Planes V) (i : ℕ) : Planes V :=
  fun v => if s v then constant base i (L v) else R v

def line (base : ℕ) (E : Edges V) (s : V → Bool) (L R : Planes V) (i : ℕ) :=
  valid base (mix base s L R i) E

variable {base j : ℕ}

theorem diff_bit (ok : base.testBit j = true) (p q : ℕ × ℕ) :
    (diff base p q).testBit j = true ↔
      colour (p.1.testBit j) (p.2.testBit j) ≠ colour (q.1.testBit j) (q.2.testBit j) := by
  simp only [diff, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, ok]
  cases p.1.testBit j <;> cases p.2.testBit j <;> cases q.1.testBit j <;>
    cases q.2.testBit j <;> decide

theorem valid_bit (T : Planes V) (E : Edges V) :
    (valid base T E).testBit j = true ↔
      base.testBit j = true ∧ Proper (adj E) (read T j) := by
  induction E with
  | nil => simp [valid, Proper, adj]
  | cons e E ih =>
    obtain ⟨u,v⟩ := e
    rw [valid, Nat.testBit_and, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, ok, g⟩
      refine ⟨ok, fun x y edge => ?_⟩
      rcases List.mem_cons.mp edge with hxy | hxy
      · cases hxy
        exact (diff_bit ok _ _).mp h
      · exact g x y hxy
    · rintro ⟨ok, h⟩
      exact ⟨(diff_bit ok _ _).mpr (h u v (List.mem_cons_self ..)), ok,
        fun x y edge => h x y (List.mem_cons_of_mem _ edge)⟩

theorem read_mix (ok : base.testBit j = true)
    (s : V → Bool) (L R : Planes V) (i : ℕ) :
    read (mix base s L R i) j = join s (read L i) (read R j) := by
  funext v
  cases t : s v with
  | false => simp [mix, t, join, read]
  | true =>
    cases a : (L v).1.testBit i <;> cases b : (L v).2.testBit i <;>
      simp [mix, t, join, read, constant, ok, a, b]

theorem line_bit (E : Edges V) (s : V → Bool) (L R : Planes V) (i : ℕ) :
    (line base E s L R i).testBit j = true ↔
      base.testBit j = true ∧ Proper (adj E) (join s (read L i) (read R j)) := by
  rw [line, valid_bit]
  exact and_congr_right fun h => by rw [read_mix h]

def panel (width : ℕ) (pack : ℕ) (v : Fin n) : ℕ × ℕ :=
  (pack >>> (width * (2*v.val)), pack >>> (width * (2*v.val+1)))

def staircase (E : Edges V) (s : V → Bool) (L : Planes V) (n : ℕ) : Bool :=
  (List.range n).all fun i => line (2^(i+1)-1) E s L L i == 2^i

/-- Each paired diagonal assignment works. Each lower entry fails. -/
theorem staircase_lower [Fintype V] [DecidableEq V]
    {E : Edges V} {s : V → Bool} {L : Planes V} {n : ℕ}
    (h : staircase E s L n = true) (K : Type*) [Field K] :
    n ≤ (flat K (Proper (adj E)) s).rank := by
  let f : Fin n → V → Colour := fun i => read L i
  let M := (flat K (Proper (adj E)) s).submatrix f f
  have law (i j : Fin n) (le : j ≤ i) : M i j ≠ 0 ↔ i = j := by
    have e := eq_of_beq (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
    have hj : j.val < i.val + 1 := Nat.lt_succ_of_le le
    have t := line_bit (base := 2^(i.val+1)-1) (j := j.val) E s L L i
    rw [e, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one] at t
    rw [show M i j = flat K (Proper (adj E)) s (read L i) (read L j) from rfl, flat_ne]
    simpa [hj, Fin.ext_iff] using t.symm
  have tri : M.IsUpperTriangular := by
    intro i j lt
    exact Classical.byContradiction fun nz => (show j < i from lt).ne
      ((law _ _ (show j < i from lt).le).mp nz).symm
  have det : M.det ≠ 0 := by
    rw [det_of_isUpperTriangular tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (law i i le_rfl).mpr rfl
  have eq := rank_of_det_ne_zero det
  rw [Fintype.card_fin] at eq
  exact eq.symm.le.trans (rank_submatrix_le _ f f)

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut
