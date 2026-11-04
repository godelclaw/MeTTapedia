import Mathlib.Tactic

/-!
# Independent two-step parity corridors in the triangular lattice

Every three edge lengths contain two hexagonal fan centres. Their two
parity pairs meet at one interior point; consecutive cells meet at a
boundary point. All centres are independent, including across cells.
These are geometric coordinate facts, without a colouring assumption.
-/

namespace FourColor.HexagonalTransportCoordinates

abbrev Point := ℤ × ℤ

/-- Adjacency in triangular coordinates, with diagonals of slope minus one. -/
def Adj (a b : Point) : Prop :=
  (b.1 = a.1+1 ∧ b.2 = a.2) ∨ (b.1 = a.1-1 ∧ b.2 = a.2) ∨
  (b.1 = a.1 ∧ b.2 = a.2+1) ∨ (b.1 = a.1 ∧ b.2 = a.2-1) ∨
  (b.1 = a.1+1 ∧ b.2 = a.2-1) ∨ (b.1 = a.1-1 ∧ b.2 = a.2+1)

def port (j : ℤ) : Point := (3*j,0)
def junction (j : ℤ) : Point := (3*j+1,1)
def centre (j : ℤ) (second : Bool) : Point :=
  if second then (3*j+2,0) else (3*j,1)
def root (j : ℤ) (second : Bool) : Point :=
  if second then (3*j+2,1) else (3*j+1,0)
def left (j : ℤ) (second : Bool) : Point :=
  if second then port (j+1) else port j
def right (j : ℤ) (second : Bool) : Point :=
  if second then junction j else junction j

/-- Counterclockwise neighbours of a hexagonal lattice vertex. -/
def rim (c : Point) (i : Fin 6) : Point :=
  match i.val with
  | 0 => (c.1+1,c.2)
  | 1 => (c.1,c.2+1)
  | 2 => (c.1-1,c.2+1)
  | 3 => (c.1-1,c.2)
  | 4 => (c.1,c.2-1)
  | _ => (c.1+1,c.2-1)

def rootIndex (second : Bool) : Fin 6 := if second then 1 else 5

theorem rim_injective (c : Point) : Function.Injective (rim c) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [rim,Prod.mk.injEq] at h ⊢ <;> omega

theorem rim_adj (c : Point) (i : Fin 6) : Adj c (rim c i) := by
  fin_cases i <;> simp [rim,Adj]

theorem root_at (j : ℤ) (b : Bool) :
    rim (centre j b) (rootIndex b) = root j b := by
  cases b <;> simp [rim,centre,root,rootIndex]

theorem endpoints_at (j : ℤ) (b : Bool) :
    rim (centre j b) (rootIndex b-1) = left j b ∧
    rim (centre j b) (rootIndex b+1) = right j b := by
  cases b
  · change (3*j,1-1) = (3*j,0) ∧ (3*j+1,1) = (3*j+1,1)
    norm_num
  · change (3*j+2+1,0) = (3*(j+1),0) ∧ (3*j+2-1,0+1) = (3*j+1,1)
    constructor <;> apply Prod.ext <;> simp <;> ring

theorem centre_injective : Function.Injective (fun p : ℤ × Bool => centre p.1 p.2) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  cases b <;> cases c <;> simp [centre,Prod.mk.injEq] at eq ⊢ <;> omega

/-- Independence holds along the entire corridor, not only inside one cell. -/
theorem centres_independent (i j : ℤ) (b c : Bool) :
    ¬ Adj (centre i b) (centre j c) := by
  cases b <;> cases c <;> simp [centre,Adj] <;> omega

/-- The support lies in a width-one strip, away from its terminal corners. -/
theorem centre_bounds (k : ℕ) (i : Fin k) (b : Bool) :
    0 ≤ (centre i.val b).1 ∧ 0 ≤ (centre i.val b).2 ∧
    (centre i.val b).1 + (centre i.val b).2 < 3*k := by
  have hi := i.isLt
  cases b <;> simp [centre] <;> omega

/-- Both ends, and every intermediate port, lie on the displayed coarse edge. -/
theorem port_bounds (k : ℕ) (i : Fin (k+1)) :
    0 ≤ (port i.val).1 ∧ (port i.val).2 = 0 ∧ (port i.val).1 ≤ 3*k := by
  have hi := i.isLt
  simp [port]
  omega

end FourColor.HexagonalTransportCoordinates
