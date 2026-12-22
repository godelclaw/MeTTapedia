import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diamond cells for a change of lattice axes

The planar Lee balls of radius r about the lattice with columns
(r,r+1) and (−r−1,r) form a partition. Rounding the two adjoint
coordinates gives the cell containing each site. Projection takes bonds
to bonds or vertices and respects every period in the center lattice.

Every shortest path between neighboring centers changes cells just
once. This also identifies its ordered product on a copied gauge field.
-/

set_option autoImplicit false

namespace Mettapedia.QuantumTheory.YangMills.DiamondCells

abbrev Point := ℤ × ℤ

def length (x : Point) : ℤ := |x.1| + |x.2|

def center (r : ℕ) (u : Point) : Point :=
  ((r : ℤ) * u.1 - (r + 1 : ℤ) * u.2, (r + 1 : ℤ) * u.1 + (r : ℤ) * u.2)

private def halfIndex (r : ℕ) : ℤ := (r : ℤ) ^ 2 + r

def index (r : ℕ) : ℤ := 2 * halfIndex r + 1

private def rounded (r : ℕ) (z : ℤ) : ℤ := (z + halfIndex r) / index r

def cell (r : ℕ) (x : Point) : Point :=
  (rounded r (r * x.1 + (r + 1 : ℤ) * x.2),
   rounded r (r * x.2 - (r + 1 : ℤ) * x.1))

variable (r : ℕ) (x y : Point)

theorem index_pos : 0 < index r := by
  unfold index halfIndex
  nlinarith [sq_nonneg (r : ℤ)]

private theorem error (z : ℤ) :
    |z - index r * rounded r z| ≤ halfIndex r := by
  have hp := index_pos r
  have ha := Int.emod_nonneg (z + halfIndex r) (ne_of_gt hp)
  have hb := Int.emod_lt_of_pos (z + halfIndex r) hp
  have he := Int.emod_add_mul_ediv (z + halfIndex r) (index r)
  apply abs_le.mpr
  unfold rounded
  unfold index at *
  omega

theorem length_sub_comm : length (x - y) = length (y - x) := by
  simp only [length, Prod.fst_sub, Prod.snd_sub, abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]

theorem triangle (z : Point) : length (x - z) ≤ length (x - y) + length (y - z) := by
  simp only [length, Prod.fst_sub, Prod.snd_sub]
  linarith [abs_sub_le x.1 y.1 z.1, abs_sub_le x.2 y.2 z.2]

private lemma corner (u v : ℤ) (hu : |u| ≤ halfIndex r) (hv : |v| ≤ halfIndex r) :
    |(r : ℤ) * u - (r+1 : ℤ) * v| + |(r+1 : ℤ) * u + (r : ℤ) * v| <
      index r * ((r : ℤ) + 1) := by
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  obtain ⟨kl,kh⟩ := abs_le.mp hv
  have hp : (0 : ℤ) ≤ 2 * r + 1 := by omega
  have h1 := mul_le_mul_of_nonneg_left hl hp
  have h2 := mul_le_mul_of_nonneg_left hh hp
  have h3 := mul_le_mul_of_nonneg_left kl hp
  have h4 := mul_le_mul_of_nonneg_left kh hp
  unfold index
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_add, add_max, max_lt_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem in_cell : length (x - center r (cell r x)) ≤ r := by
  let a := (r : ℤ) * x.1 + (r+1 : ℤ) * x.2
  let b := (r : ℤ) * x.2 - (r+1 : ℤ) * x.1
  let u := a - index r * (cell r x).1
  let v := b - index r * (cell r x).2
  have hc := corner r u v (error r a) (error r b)
  have he : (r : ℤ)*u - (r+1 : ℤ)*v = index r * (x - center r (cell r x)).1 := by
    simp only [u, v, a, b, Prod.fst_sub, center, index, halfIndex]
    ring
  have hf : (r+1 : ℤ)*u + (r : ℤ)*v = index r * (x - center r (cell r x)).2 := by
    simp only [u, v, a, b, Prod.snd_sub, center, index, halfIndex]
    ring
  have hp := index_pos r
  rw [he, hf, abs_mul, abs_mul, abs_of_pos hp, ← mul_add] at hc
  change index r * length _ < _ at hc
  have := lt_of_mul_lt_mul_left hc hp.le
  omega

theorem center_add : center r (x + y) = center r x + center r y := by
  ext <;> simp only [center, Prod.fst_add, Prod.snd_add] <;> ring

theorem center_sub : center r (x - y) = center r x - center r y := by
  ext <;> simp only [center, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem square_center :
    (center r x).1 ^ 2 + (center r x).2 ^ 2 = index r * (x.1 ^ 2 + x.2 ^ 2) := by
  simp only [center, index, halfIndex]
  ring

private theorem close_centers (h : length (center r x) ≤ 2 * r + 1) :
    length x ≤ 1 ∧ (x = 0 ∨ length (center r x) = 2 * r + 1) := by
  have hsq : index r * (x.1 ^ 2 + x.2 ^ 2) ≤ (2 * (r : ℤ) + 1)^2 := by
    rw [← square_center]
    refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) h 2)
    unfold length
    nlinarith [sq_abs (center r x).1, sq_abs (center r x).2,
      mul_nonneg (abs_nonneg (center r x).1) (abs_nonneg (center r x).2)]
  have he : (2 * (r : ℤ) + 1)^2 < index r * 2 := by
    unfold index halfIndex
    linarith
  have hs := lt_of_mul_lt_mul_left (lt_of_le_of_lt hsq he) (index_pos r).le
  have sq_abs_int (u : ℤ) : |u| ≤ u ^ 2 := by
    rcases lt_trichotomy u 0 with hu|hu|hu
    · rw [abs_of_neg hu]
      nlinarith [show u ≤ -1 by omega]
    · simp [hu]
    · rw [abs_of_pos hu]
      nlinarith [show 1 ≤ u by omega]
  have hl : |x.1| + |x.2| ≤ 1 := by linarith [sq_abs_int x.1, sq_abs_int x.2]
  refine ⟨hl, ?_⟩
  rcases x with ⟨a,b⟩
  change |a| + |b| ≤ 1 at hl
  have ha : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
    rw [abs_eq_max_neg, abs_eq_max_neg] at hl
    omega
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl rfl
  all_goals
    right
    simp [length, center, abs_of_nonneg (show 0 ≤ (r : ℤ) + 1 by omega),
      abs_of_nonpos (show -1 + -(r : ℤ) ≤ 0 by omega)]
    omega

theorem cell_eq_iff : cell r x = y ↔ length (x - center r y) ≤ r := by
  constructor
  · rintro rfl
    exact in_cell r x
  · intro h
    have hc := triangle (center r (cell r x)) x (center r y)
    rw [length_sub_comm _ x, ← center_sub] at hc
    have hw := in_cell r x
    have hm : length (center r (cell r x - y)) ≤ 2 * r := by omega
    rcases (close_centers r _ (by exact hm.trans (by omega))).2 with h₁|h₂
    · exact sub_eq_zero.mp h₁
    · omega

@[simp] theorem cell_center : cell r (center r x) = x := by
  rw [cell_eq_iff, sub_self]
  simp [length]

theorem cell_period : cell r (x + center r y) = cell r x + y := by
  rw [cell_eq_iff, center_add, add_sub_add_right_eq_sub]
  exact in_cell r x

theorem bond (h : length (x - y) ≤ 1) : length (cell r x - cell r y) ≤ 1 := by
  have hc := triangle (center r (cell r x)) x (center r (cell r y))
  rw [length_sub_comm _ x, ← center_sub] at hc
  have hw := triangle x y (center r (cell r y))
  exact (close_centers r (cell r x - cell r y) (by linarith [in_cell r x, in_cell r y])).1

/-- A quarter turn acts on cells and sites by the same rotation. -/
def turn (p : Point) : Point := (-p.2, p.1)

theorem turn_center : turn (center r x) = center r (turn x) := by
  ext <;> simp only [turn, center] <;> ring

theorem turn_cell : cell r (turn x) = turn (cell r x) := by
  rw [cell_eq_iff, ← turn_center]
  have h := in_cell r x
  simp only [turn, length, Prod.fst_sub, Prod.snd_sub, neg_sub_neg,
    abs_sub_comm (center r (cell r x)).2 x.2] at *
  linarith

/-- The order on the path is the order in the group product. -/
def along {E : Type*} [Monoid E] (U : Point → Point → E) (p : ℕ → Point) (n : ℕ) : E :=
  ((List.range n).map fun i => U (p i) (p (i+1))).prod

theorem path_bound (p : ℕ → Point) (n : ℕ)
    (h : ∀ i < n, length (p i - p (i+1)) ≤ 1) (j : ℕ) (hj : j ≤ n) :
    length (p j - p n) ≤ (n : ℤ) - j := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    simp [this, length]
  | succ n ih =>
    by_cases hjn : j = n + 1
    · simp [hjn, length]
    have h₁ := ih (fun i hi => h i (by omega)) (by omega)
    have h₂ := h n (by omega)
    have h₃ := triangle (p j) (p n) (p (n+1))
    omega

theorem cross_once (p : ℕ → Point) (ha : p 0 = center r x)
    (hb : p (2*r+1) = center r y)
    (h : ∀ i < 2*r+1, length (p i - p (i+1)) ≤ 1)
    (i : ℕ) (hi : i ≤ 2*r+1) : cell r (p i) = if i ≤ r then x else y := by
  split
  · rw [cell_eq_iff, ← ha, length_sub_comm]
    have := path_bound p i (fun j hj => h j (by omega)) 0 (Nat.zero_le i)
    omega
  · rw [cell_eq_iff, ← hb]
    have := path_bound p (2*r+1) h i hi
    omega

theorem read_copy {E : Type*} [Monoid E] (U : Point → Point → E) (hu : ∀ z, U z z = 1)
    (p : ℕ → Point) (ha : p 0 = center r x) (hb : p (2*r+1) = center r y)
    (h : ∀ i < 2*r+1, length (p i - p (i+1)) ≤ 1) :
    along (fun a b => U (cell r a) (cell r b)) p (2*r+1) = U x y := by
  have hp (n : ℕ) (hn : n ≤ 2*r+1) :
      along (fun a b => U (cell r a) (cell r b)) p n = if n ≤ r then 1 else U x y := by
    induction n with
    | zero => simp [along]
    | succ n ih =>
      have he := cross_once r x y p ha hb h
      have hh := ih (by omega)
      unfold along at hh ⊢
      rw [List.range_succ, List.map_append, List.prod_append, hh]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        he n (by omega), he (n+1) hn]
      split_ifs <;> first | omega | simp [hu]
  simpa [show ¬ 2*r+1 ≤ r by omega] using hp (2*r+1) le_rfl

end Mettapedia.QuantumTheory.YangMills.DiamondCells
