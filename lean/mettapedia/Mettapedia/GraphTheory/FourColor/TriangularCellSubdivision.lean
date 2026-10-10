import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # Darts of a uniformly subdivided triangular cell

The dual vertices are the upright and inverted elementary triangles.
Each has three cyclically ordered sides. Interior sides have their literal
adjacent triangle; boundary sides retain the original coarse side and the
segment number. These coordinates are intended for geometric recognition
of refined equatorial belts, not as a supplied row occurrence.
-/

namespace Mettapedia.GraphTheory.FourColor.TriangularCellSubdivision

abbrev Triangle (k : ℕ) :=
  {t : Bool × Fin k × Fin k //
    t.2.1.val + t.2.2.val + (if t.1 then 1 else 0) < k}

abbrev Dart (k : ℕ) := Triangle k × Fin 3

def up (k i j : ℕ) (bound : i+j < k) : Triangle k :=
  ⟨(false, ⟨i, by omega⟩, ⟨j, by omega⟩), by simpa using bound⟩

def down (k i j : ℕ) (bound : i+j+1 < k) : Triangle k :=
  ⟨(true, ⟨i, by omega⟩, ⟨j, by omega⟩), by simpa using bound⟩

def Boundary {k : ℕ} (d : Dart k) : Prop :=
  d.1.1.1 = false ∧
    ((d.2 = 0 ∧ d.1.1.2.2.val = 0) ∨
     (d.2 = 1 ∧ d.1.1.2.1.val+d.1.1.2.2.val+1 = k) ∨
     (d.2 = 2 ∧ d.1.1.2.1.val = 0))

instance {k : ℕ} (d : Dart k) : Decidable (Boundary d) := by
  unfold Boundary
  infer_instance

/-- Boundary sides stay put. Only interior sides cross a cell edge. -/
def flip {k : ℕ} (d : Dart k) : Dart k :=
  let i := d.1.1.2.1.val
  let j := d.1.1.2.2.val
  if h : d.1.1.1 = true then
    have bound : i+j+1 < k := by simpa [i,j,h] using d.1.2
    if d.2 = 0 then (up k (i+1) j (by omega), 2)
    else if d.2 = 1 then (up k i (j+1) (by omega), 0)
    else (up k i j (by omega), 1)
  else
    have value : d.1.1.1 = false := Bool.eq_false_iff.mpr h
    have bound : i+j < k := by simpa [i,j,value] using d.1.2
    if d.2 = 0 then
      if hj : 0 < j then (down k i (j-1) (by omega), 1) else d
    else if d.2 = 1 then
      if hb : i+j+1 < k then (down k i j hb, 2) else d
    else
      if hi : 0 < i then (down k (i-1) j (by omega), 0) else d

@[simp] theorem flip_down_zero (k i j : ℕ) (bound : i+j+1 < k) :
    flip (down k i j bound, 0) = (up k (i+1) j (by omega), 2) := by
  simp [flip,down]

@[simp] theorem flip_down_one (k i j : ℕ) (bound : i+j+1 < k) :
    flip (down k i j bound, 1) = (up k i (j+1) (by omega), 0) := by
  simp [flip,down]

@[simp] theorem flip_down_two (k i j : ℕ) (bound : i+j+1 < k) :
    flip (down k i j bound, 2) = (up k i j (by omega), 1) := by
  simp [flip,down]

theorem flip_up_zero (k i j : ℕ) (bound : i+j < k) (positive : 0 < j) :
    flip (up k i j bound, 0) = (down k i (j-1) (by omega), 1) := by
  simp [flip,up,positive]

theorem flip_up_one (k i j : ℕ) (bound : i+j < k) (interior : i+j+1 < k) :
    flip (up k i j bound, 1) = (down k i j interior, 2) := by
  simp [flip,up,interior]

theorem flip_up_two (k i j : ℕ) (bound : i+j < k) (positive : 0 < i) :
    flip (up k i j bound, 2) = (down k (i-1) j (by omega), 0) := by
  simp [flip,up,positive]

theorem flip_up_zero_boundary (k i : ℕ) (bound : i < k) :
    flip (up k i 0 (by omega), 0) = (up k i 0 (by omega), 0) := by
  simp [flip,up]

theorem flip_up_one_boundary (k i j : ℕ) (bound : i+j < k) (edge : i+j+1 = k) :
    flip (up k i j bound, 1) = (up k i j bound, 1) := by
  simp [flip,up,show ¬i+j+1 < k by omega]

theorem flip_up_two_boundary (k j : ℕ) (bound : j < k) :
    flip (up k 0 j (by omega), 2) = (up k 0 j (by omega), 2) := by
  simp [flip,up]

theorem flip_involutive {k : ℕ} (d : Dart k) : flip (flip d) = d := by
  rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,side⟩
  cases b
  · have h : i.val+j.val < k := by simpa using bound
    change flip (flip (up k i.val j.val h, side)) = _
    fin_cases side
    · change flip (flip (up k i.val j.val h, (0 : Fin 3))) =
        (up k i.val j.val h, (0 : Fin 3))
      by_cases positive : 0 < j.val
      · rw [flip_up_zero _ _ _ _ positive,flip_down_one]
        simp [show j.val-1+1 = j.val by omega]
      · have zero : j.val = 0 := by omega
        simp [flip,up,zero]
    · change flip (flip (up k i.val j.val h, (1 : Fin 3))) =
        (up k i.val j.val h, (1 : Fin 3))
      by_cases interior : i.val+j.val+1 < k
      · rw [flip_up_one _ _ _ _ interior,flip_down_two]
      · rw [flip_up_one_boundary _ _ _ _ (by omega)]
        exact flip_up_one_boundary _ _ _ _ (by omega)
    · change flip (flip (up k i.val j.val h, (2 : Fin 3))) =
        (up k i.val j.val h, (2 : Fin 3))
      by_cases positive : 0 < i.val
      · rw [flip_up_two _ _ _ _ positive,flip_down_zero]
        simp [show i.val-1+1 = i.val by omega]
      · have zero : i.val = 0 := by omega
        simp [flip,up,zero]
  · have h : i.val+j.val+1 < k := by simpa using bound
    change flip (flip (down k i.val j.val h, side)) = _
    fin_cases side
    · change flip (flip (down k i.val j.val h, (0 : Fin 3))) =
        (down k i.val j.val h, (0 : Fin 3))
      rw [flip_down_zero,flip_up_two _ _ _ _ (by omega)]
      simp
    · change flip (flip (down k i.val j.val h, (1 : Fin 3))) =
        (down k i.val j.val h, (1 : Fin 3))
      rw [flip_down_one,flip_up_zero _ _ _ _ (by omega)]
      simp
    · change flip (flip (down k i.val j.val h, (2 : Fin 3))) =
        (down k i.val j.val h, (2 : Fin 3))
      rw [flip_down_two,flip_up_one _ _ _ _ h]

/-- Crossing an interior side changes the elementary triangle. -/
theorem flip_vertex_ne {k : ℕ} (d : Dart k) (h : ¬ Boundary d) :
    (flip d).1 ≠ d.1 := by
  rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,side⟩
  cases b <;> fin_cases side
  all_goals simp [Boundary] at h
  · have positive : 0 < j.val := by omega
    simp [flip,down,positive]
  · have interior : i.val+j.val+1 < k := by
      have hb : i.val+j.val < k := by simpa using bound
      omega
    simp [flip,down,interior]
  · have positive : 0 < i.val := by omega
    simp [flip,down,positive]
  · simp [flip,up]
  · simp [flip,up]
  · simp [flip,up]

/-- The fixed sides are precisely the boundary, not hidden interior loops. -/
theorem flip_eq_self_iff {k : ℕ} (d : Dart k) : flip d = d ↔ Boundary d := by
  constructor
  · intro same
    by_contra h
    exact flip_vertex_ne d h (congrArg Prod.fst same)
  · rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,side⟩
    rintro ⟨hb,hs⟩
    change b = false at hb
    change (side = 0 ∧ j.val = 0) ∨
      (side = 1 ∧ i.val+j.val+1 = k) ∨ (side = 2 ∧ i.val = 0) at hs
    subst b
    rcases hs with ⟨hs,hj⟩ | ⟨hs,hij⟩ | ⟨hs,hi⟩ <;> subst side
    · simp [flip,hj]
    · simp [flip,show ¬i.val+j.val+1 < k by omega]
    · simp [flip,hi]

theorem boundary_flip_iff {k : ℕ} (d : Dart k) : Boundary (flip d) ↔ Boundary d := by
  rw [← flip_eq_self_iff,← flip_eq_self_iff,flip_involutive]
  exact eq_comm

/-- Segments on two sides of a coarse edge have opposite orders. -/
def reverse {k : ℕ} (t : Fin k) : Fin k := ⟨k-1-t.val,by omega⟩

@[simp] theorem reverse_reverse {k : ℕ} (t : Fin k) : reverse (reverse t) = t := by
  apply Fin.ext
  simp only [reverse]
  omega

/-- Every retained boundary dart has an original side and segment number. -/
def boundaryDart {k : ℕ} (side : Fin 3) (t : Fin k) : Dart k :=
  if side = 0 then (up k t.val 0 (by omega),0)
  else if side = 1 then (up k (reverse t).val t.val (by simp only [reverse]; omega),1)
  else (up k 0 (reverse t).val (by simp only [reverse]; omega),2)

@[simp] theorem boundaryDart_zero {k : ℕ} (t : Fin k) :
    boundaryDart 0 t = (up k t.val 0 (by omega),0) := by simp [boundaryDart]

@[simp] theorem boundaryDart_one {k : ℕ} (t : Fin k) :
    boundaryDart 1 t = (up k (reverse t).val t.val (by simp only [reverse]; omega),1) := by
  simp [boundaryDart]

@[simp] theorem boundaryDart_two {k : ℕ} (t : Fin k) :
    boundaryDart 2 t = (up k 0 (reverse t).val (by simp only [reverse]; omega),2) := by
  simp [boundaryDart]

theorem boundaryDart_boundary {k : ℕ} (side : Fin 3) (t : Fin k) :
    Boundary (boundaryDart side t) := by
  fin_cases side <;> simp [Boundary,boundaryDart,up,reverse]
  omega

@[simp] theorem boundaryDart_side {k : ℕ} (side : Fin 3) (t : Fin k) :
    (boundaryDart side t).2 = side := by
  fin_cases side <;> simp [boundaryDart]

def segment {k : ℕ} (d : Dart k) : Fin k :=
  if d.2 = 0 then d.1.1.2.1
  else if d.2 = 1 then d.1.1.2.2
  else reverse d.1.1.2.2

@[simp] theorem segment_boundaryDart {k : ℕ} (side : Fin 3) (t : Fin k) :
    segment (boundaryDart side t) = t := by
  fin_cases side <;> simp [boundaryDart,segment,up]

theorem boundaryDart_segment {k : ℕ} (d : Dart k) (h : Boundary d) :
    boundaryDart d.2 (segment d) = d := by
  rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,side⟩
  rcases h with ⟨hb,hs⟩
  change b = false at hb
  change (side = 0 ∧ j.val = 0) ∨
    (side = 1 ∧ i.val+j.val+1 = k) ∨ (side = 2 ∧ i.val = 0) at hs
  subst b
  rcases hs with ⟨hs,hj⟩ | ⟨hs,hij⟩ | ⟨hs,hi⟩ <;> subst side
  · simp [boundaryDart,segment,up]
    apply Fin.ext
    exact hj.symm
  · simp [boundaryDart,segment,up,reverse]
    apply Fin.ext
    change k-1-j.val = i.val
    omega
  · simp [boundaryDart,segment,up,reverse]
    apply And.intro
    · apply Fin.ext
      change 0 = i.val
      omega
    · apply Fin.ext
      change k-1-(k-1-j.val) = j.val
      omega

end Mettapedia.GraphTheory.FourColor.TriangularCellSubdivision
