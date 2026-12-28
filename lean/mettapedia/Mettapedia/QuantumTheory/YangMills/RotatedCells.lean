import Mettapedia.QuantumTheory.YangMills.DiamondCells

/-!
# Square cells at integral angles

The planar columns (a,b), (−b,a) have squared length of odd parity.
Nearest-center rounding then sends a fine edge to a coarse edge or
a vertex. In particular a horizontal step cannot cross two cell walls,
since these meet at half-integral heights.
-/

set_option autoImplicit false

namespace Mettapedia.QuantumTheory.YangMills.RotatedCells

open DiamondCells (Point length turn)

/-- A positive first column of an integral scaled rotation. -/
structure Frame where
  a : ℤ
  b : ℤ
  ha : 0 < a
  hb : 0 < b
  opposite : ∃ k : ℤ, a - b = 2 * k + 1

namespace Frame

variable (f : Frame)

def index : ℤ := f.a ^ 2 + f.b ^ 2

def center (x : Point) : Point :=
  (f.a * x.1 - f.b * x.2, f.b * x.1 + f.a * x.2)

def adj (x : Point) : Point :=
  (f.a * x.1 + f.b * x.2, f.a * x.2 - f.b * x.1)

private def round (z : ℤ) := (z + f.index / 2) / f.index

def cell (x : Point) : Point := (f.round (f.adj x).1, f.round (f.adj x).2)

theorem index_pos : 0 < f.index := by
  unfold index
  nlinarith [f.ha, f.hb]

private theorem odd_index : f.index = 2 * (f.index / 2) + 1 := by
  obtain ⟨k, hk⟩ := f.opposite
  have he : f.index = 2 * (2 * k ^ 2 + 2 * k + f.a * f.b) + 1 := by
    unfold index
    nlinarith [congrArg (fun z : ℤ => z^2) hk]
  omega

private theorem round_spec (z : ℤ) :
    |2 * (z - f.index * f.round z)| < f.index := by
  have hp := f.index_pos
  have h := Int.emod_add_mul_ediv (z + f.index / 2) f.index
  have h₁ := Int.emod_lt_of_pos (z + f.index / 2) hp
  have h₂ := Int.emod_nonneg (z + f.index / 2) hp.ne'
  have := f.odd_index
  apply abs_lt.mpr
  unfold round
  omega

private theorem round_iff (z n : ℤ) :
    f.round z = n ↔ |2 * (z - f.index * n)| < f.index := by
  constructor
  · intro hn
    rw [← hn]
    exact f.round_spec z
  intro hn
  have h₁ := abs_lt.mp hn
  have h₂ := abs_lt.mp (f.round_spec z)
  have hp := f.index_pos
  rcases lt_trichotomy (f.round z) n with h|h|h
  · have := mul_le_mul_of_nonneg_left (show f.round z + 1 ≤ n by omega) hp.le
    linarith
  · exact h
  · have := mul_le_mul_of_nonneg_left (show n + 1 ≤ f.round z by omega) hp.le
    linarith

/-- Characterization by strict half-width tests. -/
theorem cell_eq_iff (x y : Point) : f.cell x = y ↔
    |2 * (f.adj (x - f.center y)).1| < f.index ∧
    |2 * (f.adj (x - f.center y)).2| < f.index := by
  have he : f.adj (x - f.center y) =
      ((f.adj x).1 - f.index * y.1, (f.adj x).2 - f.index * y.2) := by
    ext <;> simp only [adj, center, Prod.fst_sub, Prod.snd_sub, index] <;> ring
  rw [he]
  simp only [cell, Prod.ext_iff, f.round_iff]

@[simp] theorem cell_center (x : Point) : f.cell (f.center x) = x := by
  rw [f.cell_eq_iff, sub_self]
  simpa [adj] using f.index_pos

theorem cell_period (x y : Point) : f.cell (x + f.center y) = f.cell x + y := by
  have h := (f.cell_eq_iff x (f.cell x)).mp rfl
  have he : x + f.center y - f.center (f.cell x + y) = x - f.center (f.cell x) := by
    ext <;> simp only [center, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring
  rw [f.cell_eq_iff, he]
  exact h

theorem turn_cell (x : Point) : f.cell (turn x) = turn (f.cell x) := by
  have h := (f.cell_eq_iff x (f.cell x)).mp rfl
  have he : f.adj (turn x - f.center (turn (f.cell x))) =
      turn (f.adj (x - f.center (f.cell x))) := by
    ext <;> simp only [turn, center, Prod.fst_sub, Prod.snd_sub, adj] <;> ring
  rw [f.cell_eq_iff, he]
  simpa only [turn, mul_neg, abs_neg] using And.intro h.2 h.1

private lemma crossing {z w u : ℤ} (hz : |2 * z| < f.index)
    (hu : 0 < u) (hu' : u ≤ f.index)
    (hw : |2 * (z + u - f.index * w)| < f.index) :
    w = 0 ∨ (w = 1 ∧ f.index < 2 * z + 2 * u) := by
  have hp := f.index_pos
  obtain ⟨hl,hh⟩ := abs_lt.mp hz
  obtain ⟨kl,kh⟩ := abs_lt.mp hw
  rcases lt_trichotomy w 0 with h|h|h
  · have := mul_le_mul_of_nonneg_left (show w ≤ -1 by omega) hp.le
    linarith
  · exact Or.inl h
  · by_cases he : w = 1
    · refine Or.inr ⟨he, ?_⟩
      subst w
      linarith
    have := mul_le_mul_of_nonneg_left (show 2 ≤ w by omega) hp.le
    linarith

/-- Two simultaneous wall crossings would place twice the second
coordinate of the initial site strictly within one of an odd integer. -/
theorem corner (x : Point) (hu : |2 * (f.adj x).1| < f.index)
    (hv : |2 * (f.adj x).2| < f.index)
    (hu' : f.index < 2 * (f.adj x).1 + 2 * f.a)
    (hv' : f.index < 2 * (-(f.adj x).2) + 2 * f.b) : False := by
  have he : f.b * (f.adj x).1 + f.a * (f.adj x).2 = f.index * x.2 := by
    simp only [adj, index]
    ring
  have hab : 2 * f.a * f.b ≤ f.index := by
    unfold index
    nlinarith [sq_nonneg (f.a - f.b)]
  have lo : f.b - f.a - 1 < 2 * x.2 := by
    apply lt_of_mul_lt_mul_left _ f.index_pos.le
    linarith only [he, hab, mul_lt_mul_of_pos_left hu' f.hb,
      mul_lt_mul_of_pos_left (abs_lt.mp hv).1 f.ha]
  have hi : 2 * x.2 < f.b - f.a + 1 := by
    apply lt_of_mul_lt_mul_left _ f.index_pos.le
    linarith only [he, hab, mul_lt_mul_of_pos_left hv' f.ha,
      mul_lt_mul_of_pos_left (abs_lt.mp hu).2 f.hb]
  obtain ⟨k, hk⟩ := f.opposite
  omega

private theorem right_origin (x : Point) (hx : f.cell x = 0) :
    length (f.cell (x + (1,0))) ≤ 1 := by
  have he := (f.cell_eq_iff x 0).mp hx
  have h₀ : f.center 0 = 0 := by simp [center]
  rw [h₀, sub_zero] at he
  let z := f.cell (x + (1,0))
  have h₁ : |2 * ((f.adj x).1 + f.a - f.index * z.1)| < f.index := by
    have eq : (f.adj (x + (1,0))).1 = (f.adj x).1 + f.a := by simp [adj, add_right_comm, mul_add]
    change |2 * ((f.adj x).1 + f.a - f.index * f.round (f.adj (x + (1,0))).1)| < f.index
    rw [← eq]
    exact f.round_spec _
  have h₂ : |2 * (-(f.adj x).2 + f.b - f.index * (-z.2))| < f.index := by
    have eq : -(f.adj x).2 + f.b - f.index * (-z.2) =
        -((f.adj (x + (1,0))).2 - f.index * z.2) := by
      simp only [adj, Prod.fst_add, Prod.snd_add]
      ring
    rw [eq, mul_neg, abs_neg]
    exact f.round_spec _
  have h₃ : f.a ≤ f.index ∧ f.b ≤ f.index := by
    unfold index
    have a1 := f.ha
    have b1 := f.hb
    constructor <;> nlinarith [show f.a ≥ 1 by omega, show f.b ≥ 1 by omega]
  have h₄ := f.crossing he.1 f.ha h₃.1 h₁
  have h₅ := f.crossing (show |2 * (-(f.adj x).2)| < f.index by
    rw [mul_neg, abs_neg]; exact he.2) f.hb h₃.2 h₂
  change |z.1| + |z.2| ≤ 1
  rw [abs_eq_max_neg, abs_eq_max_neg]
  rcases h₄ with hz|⟨hz,hu⟩ <;> rcases h₅ with hw|⟨hw,hv⟩
  · omega
  · omega
  · omega
  · exact (f.corner x he.1 he.2 hu hv).elim

theorem right (x : Point) :
    length (f.cell (x + (1,0)) - f.cell x) ≤ 1 := by
  let y := x - f.center (f.cell x)
  have he : x = y + f.center (f.cell x) := (sub_add_cancel _ _).symm
  have h₀ := f.cell_period y (f.cell x)
  rw [← he] at h₀
  have hy : f.cell y = 0 := by
    exact add_right_cancel (h₀.symm.trans (zero_add _).symm)
  have he' : x + (1,0) = y + (1,0) + f.center (f.cell x) := by
    rw [add_right_comm, ← he]
  rw [he', f.cell_period, add_sub_cancel_right]
  exact f.right_origin y hy

theorem up (x : Point) :
    length (f.cell (x + (0,1)) - f.cell x) ≤ 1 := by
  let y : Point := (x.2, -x.1)
  have he : turn y = x := by simp [turn, y]
  have he' : turn (y + (1,0)) = x + (0,1) := by
    ext <;> simp [turn, y]
  rw [← he', ← he, f.turn_cell, f.turn_cell]
  simpa only [turn, length, Prod.fst_sub, Prod.snd_sub, neg_sub_neg, abs_sub_comm,
    add_comm] using f.right y

/-- An edge of the fine lattice projects to a vertex or one edge. -/
theorem bond (x y : Point) (h : length (x - y) ≤ 1) :
    length (f.cell x - f.cell y) ≤ 1 := by
  simp only [length, Prod.fst_sub, Prod.snd_sub, abs_eq_max_neg] at h
  have hc : x = y ∨ x = y + (1,0) ∨ y = x + (1,0) ∨ x = y + (0,1) ∨ y = x + (0,1) := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    omega
  rcases hc with h₁|h₁|h₁|h₁|h₁
  · simp [h₁, length]
  · rw [h₁]; exact f.right y
  · rw [h₁, DiamondCells.length_sub_comm]; exact f.right x
  · rw [h₁]; exact f.up y
  · rw [h₁, DiamondCells.length_sub_comm]; exact f.up x

/-- Moving a largest positive coordinate one step toward zero stays in the cell. -/
theorem inward (i j : ℤ) (hi : 0 < i) (hj : |j| ≤ i)
    (h : f.cell (i,j) = 0) : f.cell (i-1,j) = 0 := by
  have hz : f.center 0 = 0 := by simp [center]
  rw [f.cell_eq_iff, hz, sub_zero] at h ⊢
  simp only [adj, abs_lt] at h ⊢
  obtain ⟨hl,hh⟩ := abs_le.mp hj
  have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) f.ha.le
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) f.hb.le
  have h₃ := mul_le_mul_of_nonneg_left hl f.hb.le
  have h₄ := mul_le_mul_of_nonneg_left hh f.ha.le
  rcases le_total j 0 with hj'|hj'
  · have h₅ := mul_le_mul_of_nonneg_left hj' f.ha.le
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [f.index_pos, f.ha, f.hb]
  · have h₅ := mul_le_mul_of_nonneg_left hj' f.hb.le
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [f.index_pos, f.ha, f.hb]

private def Descends (x : Point) : Prop :=
  ∃ y : Point, f.cell y = 0 ∧ length (x - y) = 1 ∧ length y + 1 = length x

private theorem turn_descent (x : Point) (h : f.Descends (turn x)) : f.Descends x := by
  obtain ⟨y,hy,h₁,h₂⟩ := h
  let z : Point := (y.2, -y.1)
  have he : turn z = y := by simp [turn, z]
  rw [← he, f.turn_cell] at hy
  rw [← he] at h₁ h₂
  refine ⟨z, ?_, ?_, ?_⟩
  · simpa only [turn, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      neg_eq_zero, and_comm] using hy
  · simpa only [turn, length, Prod.fst_sub, Prod.snd_sub, neg_sub_neg, abs_sub_comm,
      add_comm] using h₁
  · simpa only [turn, length, abs_neg, add_comm] using h₂

private theorem descent_first (x : Point) (h₀ : f.cell x = 0)
    (h : 0 < x.1 ∧ |x.2| ≤ x.1) : f.Descends x := by
  refine ⟨(x.1 - 1,x.2), f.inward x.1 x.2 h.1 h.2 h₀, ?_, ?_⟩
  · simp [length]
  · simp only [length, abs_eq_max_neg]
    omega

/-- Each noncentral site has a neighbor in the same cell one unit closer to the center. -/
theorem descent (x : Point) (h₀ : f.cell x = 0) (hx : x ≠ 0) :
    ∃ y : Point, f.cell y = 0 ∧ length (x - y) = 1 ∧ length y + 1 = length x := by
  let P (u : Point) := 0 < u.1 ∧ |u.2| ≤ u.1
  have hh : P x ∨ P (turn x) ∨ P (turn (turn x)) ∨ P (turn (turn (turn x))) := by
    simp only [P, turn, abs_eq_max_neg]
    simp only [ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hx
    omega
  have hz : turn 0 = 0 := by simp [turn]
  rcases hh with h|h|h|h
  · exact f.descent_first _ h₀ h
  · exact f.turn_descent x (f.descent_first _ (by rw [f.turn_cell, h₀, hz]) h)
  · apply f.turn_descent x
    exact f.turn_descent _ (f.descent_first _ (by rw [f.turn_cell, f.turn_cell, h₀, hz, hz]) h)
  · apply f.turn_descent x
    apply f.turn_descent
    exact f.turn_descent _ (f.descent_first _
      (by rw [f.turn_cell, f.turn_cell, f.turn_cell, h₀, hz, hz, hz]) h)

/-- The middle edge of a path symmetric under reflection through the
midpoint of the two centers goes from one cell to the other. -/
theorem middle_edge (i j : ℤ) (hi : f.a = 2 * i + 1) (hj : f.b = 2 * j) :
    f.cell (i,j) = 0 ∧ f.cell (i+1,j) = (1,0) := by
  have h₁ : f.adj ((i,j) - f.center 0) = ((f.index - f.a) / 2, j) := by
    ext
    · simp [adj, center]
      have h : f.index - f.a = 2 * (f.a * i + f.b * j) := by
        unfold index
        rw [hi, hj]
        ring
      rw [h]
      omega
    · simp [adj, center, hi, hj]
      ring
  have h₂ : f.adj ((i+1,j) - f.center (1,0)) = (-((f.index - f.a) / 2), -j) := by
    rw [← show -((f.adj ((i,j) - f.center 0)).1) = -((f.index - f.a) / 2)
          by rw [h₁], ← show -((f.adj ((i,j) - f.center 0)).2) = -j by rw [h₁]]
    ext <;> simp [adj, center, hi, hj] <;> ring
  have h₃ : f.a ≤ f.index ∧ f.b < f.index := by
    unfold index
    constructor <;> nlinarith [f.ha, f.hb, show f.a ≥ 1 from f.ha, show f.b ≥ 1 from f.hb]
  rw [f.cell_eq_iff, f.cell_eq_iff, h₁, h₂]
  simp only [abs_lt]
  have := f.ha
  have := f.hb
  omega

end Frame
end Mettapedia.QuantumTheory.YangMills.RotatedCells
