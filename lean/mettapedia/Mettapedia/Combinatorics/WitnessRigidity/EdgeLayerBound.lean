import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerPerm

/-!
# How many edge observations survive removing row and column effects?

Normalize a family of cell measurements by taking mixed differences at
an arbitrary anchor. Rank at most one means a single common layer
reconstructs every measurement after adding row and column functions.
For a grid of distinct permutations, even allowing repeats away from a
chosen triple of rows, this forces a strict width bound.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
open Equiv Equiv.Perm Matrix

variable {K I J X : Type*} [Field K]

/-- Row and column functions have zero mixed differences. -/
def mixed (B : I → J → X → K) (r : I) (c : J) : Matrix (I × J) X K :=
  Matrix.of fun ij x => B ij.1 ij.2 x - B r ij.2 x - B ij.1 c x + B r c x

def OneLayer (B : I → J → X → K) : Prop :=
  ∃ (a : I → X → K) (b : J → X → K) (t : I → J → K) (d : X → K),
    ∀ i j x, B i j x = a i x + b j x + t i j * d x

variable {B : I → J → X → K}

theorem mixed_small_iff [Fintype X] (r : I) (c : J) :
    (mixed B r c).rank ≤ 1 ↔ OneLayer B := by
  constructor
  · intro h
    obtain ⟨t,d,eq⟩ := rank_one_form _ h
    refine ⟨fun i x => B i c x - B r c x, B r, fun i j => t (i,j), d, ?_⟩
    intro i j x
    rw [← eq]
    simp only [mixed, Matrix.of_apply]
    ring
  · rintro ⟨a,b,t,d,eq⟩
    let u : I × J → K := fun ij => t ij.1 ij.2 - t r ij.2 - t ij.1 c + t r c
    have e : mixed B r c = vecMulVec u d := by
      ext ij x
      simp only [mixed, Matrix.of_apply, eq, vecMulVec_apply, u]
      ring
    rw [e]
    exact rank_vecMulVec_le _ _

theorem OneLayer.line (h : OneLayer B) (i k : I) :
    OnLine fun j x => B i j x - B k j x := by
  obtain ⟨a,b,t,d,eq⟩ := h
  refine ⟨fun j => t i j - t k j, fun x => a i x - a k x, d, ?_⟩
  intro j x
  simp only [eq]
  ring

variable {A : Type*} [DecidableEq A] [Fintype A] [Fintype J]
    {P : I → J → Perm A}

/-- Each row is injective and labels at the same column in distinct
rows differ. Labels in different rows and different columns may coincide. -/
structure Separate (P : I → J → Perm A) : Prop where
  rows : ∀ i, Function.Injective (P i)
  cols : ∀ j, Function.Injective (fun i => P i j)

def layers (P : I → J → Perm A) (i : I) (j : J) := edge (P i j)

theorem Separate.bound (sep : Separate P) (h : OneLayer (layers P))
    {i k : I} (ne : i ≠ k) : Fintype.card J ≤ 2 * (Fintype.card A - 2).factorial :=
  perm_line_bound (sep.rows i) (q := P k) (fun j => (sep.cols j).ne ne) (h.line i k)

theorem Separate.strict (sep : Separate P) (h : OneLayer (layers P))
    (size : 4 ≤ Fintype.card A) {i k l : I} (ik : i ≠ k) (kl : k ≠ l) (il : i ≠ l) :
    Fintype.card J < 2 * (Fintype.card A - 2).factorial := by
  by_contra! full
  have pos : 0 < Fintype.card J :=
    lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.factorial_pos _)) full
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp pos
  have opp {r s : I} (ne : r ≠ s) : sign (P s j) = -sign (P r j) :=
    perm_line_sign (sep.rows r) (q := P s) (fun t => (sep.cols t).ne ne)
      (h.line r s) size full j
  have e := opp il
  rw [opp kl, opp ik, neg_neg] at e
  have bad : (1 : ℤˣ) = -1 := by
    apply mul_left_cancel (a := sign (P i j))
    rw [mul_one, mul_neg_one]
    exact e
  exact (by decide : (1 : ℤˣ) ≠ -1) bad

/-- This lower bound does not require the edge determinant to vanish. -/
theorem Separate.rank_ge_two (sep : Separate P) (size : 4 ≤ Fintype.card A)
    (wide : 2 * (Fintype.card A - 2).factorial ≤ Fintype.card J)
    {i k l : I} (ik : i ≠ k) (kl : k ≠ l) (il : i ≠ l) (r : I) (c : J) :
    2 ≤ (mixed (layers P) r c).rank := by
  by_contra! bad
  exact (sep.strict ((mixed_small_iff r c).mp (by omega)) size ik kl il).not_ge wide

theorem four_rank (P : Fin 4 → Fin 4 → Perm (Fin 4))
    (inj : Function.Injective (Function.uncurry P)) (r c : Fin 4) :
    2 ≤ (mixed (layers P) r c).rank := by
  have sep : Separate P := by
    constructor
    · exact fun i _ _ e => congrArg Prod.snd (inj (a₁ := (i,_)) (a₂ := (i,_)) e)
    · exact fun j _ _ e => congrArg Prod.fst (inj (a₁ := (_,j)) (a₂ := (_,j)) e)
  exact sep.rank_ge_two (by decide) (by decide)
    (i := 0) (k := 1) (l := 2) (by decide) (by decide) (by decide) r c

end Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
