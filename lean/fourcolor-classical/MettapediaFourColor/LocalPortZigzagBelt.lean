import MettapediaFourColor.LocalPortZigzagSupply

/-!
# Recognizing all intermediate cuts from the ring edges
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k n : ℕ} {C : Frame G (Fin k)}

/-- Number the cycles from 0 to n. Apart from the original ends
only the vertex arrangement and the displayed edges are needed. -/
structure Belt (C : Frame G (Fin k)) (n : ℕ) where
  width : 2 ≤ k
  row : ℕ → Slot k → V
  distinct : ∀ {i j}, i ≤ n → j ≤ n → ∀ {x y}, row i x = row j y → i = j ∧ x = y
  fresh : ∀ i, i ≤ n → ∀ x, ¬C.side (row i x)
  all : ∀ v, C.side v ∨ ∃ i ≤ n, ∃ t, row i t = v
  start : ∀ i, row 0 (true,i) = C.dst (true,i)
  stop : ∀ i, row n (false,i) = C.dst (false,i)
  pair : ∀ j, j ≤ n → ∀ i, G.Adj (row j (true,i)) (row j (false,i))
  turn : ∀ j, j ≤ n → ∀ i, G.Adj (row j (false,i)) (row j (true,finRotate k i))
  wire : ∀ j, j < n → ∀ i, G.Adj (row j (false,i)) (row (j+1) (true,i))

namespace Belt

def last (h : Belt C 0) : Last C where
  width := h.width
  atV := h.row 0
  out := C.src
  inj := fun _ _ e => (h.distinct le_rfl le_rfl e).2
  away := fun i j e => h.fresh 0 le_rfl j (e ▸ C.near i)
  spoke := by
    rintro ⟨b,i⟩
    cases b
    · rw [h.stop]; exact (C.edge _).symm
    rw [h.start]; exact (C.edge _).symm
  rung := h.pair 0 le_rfl
  diag := h.turn 0 le_rfl
  enter := by
    rintro ⟨b,i⟩
    cases b
    · exact ⟨rfl,h.stop _⟩
    exact ⟨rfl,h.start _⟩
  all := by
    intro x
    rcases h.all x with v|⟨j,l,t,rfl⟩
    · exact .inl v
    exact .inr ⟨t,by rw [Nat.eq_zero_of_le_zero l]⟩

variable (h : Belt C (n + 1))

def first : Hoop G k where
  width := h.width
  atV := h.row 0
  out t := if t.1 then C.src (true,t.2) else h.row 1 (true,t.2)
  inj := fun _ _ e => (h.distinct (Nat.zero_le _) (Nat.zero_le _) e).2
  away := by
    rintro ⟨b,i⟩ j e
    cases b
    · exact Nat.one_ne_zero (h.distinct (by omega : 1 ≤ n + 1) (Nat.zero_le _) e).1
    exact h.fresh 0 (Nat.zero_le _) j (e ▸ C.near (true,i))
  spoke := by
    rintro ⟨b,i⟩
    cases b
    · exact h.wire 0 (by omega) i
    rw [h.start]; exact (C.edge _).symm
  rung := h.pair 0 (Nat.zero_le _)
  diag := h.turn 0 (Nat.zero_le _)

def inside (x : V) := C.side x ∨ ∃ t, h.row 0 t = x

theorem beyond {m} (pos : 0 < m) (bound : m ≤ n + 1) (t) :
    ¬h.inside (h.row m t) := by
  rintro (a|⟨j,b⟩)
  · exact h.fresh m bound t a
  exact pos.ne (h.distinct (Nat.zero_le _) bound b).1

end Belt

end Zigzag

end
end FourColor.Augment.Local.Port.Height
