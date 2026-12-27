import MettapediaFourColor.LocalPortZigzagHex

/-!
# Reading the two cap boundaries from the extreme levels
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ}

namespace Profile
variable (p : Profile G k n) (g : Geometry G)

def front : ∀ j, j ≤ n → Front p j
  | 0, _ => p.initial
  | j+1, h => (front j (by omega)).advance g h

def caps (x : V) := p.h x = 0 ∨ p.h x = 2*n + 3

def row (j : ℕ) (t : Slot k) :=
  if h : j ≤ n then
    if t.1 then (p.front g j h).l t.2 else (p.front g j h).r t.2
  else p.rim t.2

theorem at_lower (j : ℕ) (h : j ≤ n) (i : Fin k) :
    p.row g j (true,i) = (p.front g j h).l i := by simp [row,h]

theorem at_upper (j : ℕ) (h : j ≤ n) (i : Fin k) :
    p.row g j (false,i) = (p.front g j h).r i := by simp [row,h]

theorem height (j : ℕ) (h : j ≤ n) (t : Slot k) :
    p.h (p.row g j t) = 2*j + if t.1 then 1 else 2 := by
  rcases t with ⟨b,i⟩
  cases b
  · rw [p.at_upper g j h]; exact (p.front g j h).upper _
  rw [p.at_lower g j h]; exact (p.front g j h).level _

theorem clear (j : ℕ) (h : j ≤ n) (t : Slot k) : ¬p.caps (p.row g j t) := by
  unfold caps
  rw [p.height g j h]; split <;> omega

theorem distinct {i j} (u : i ≤ n) (v : j ≤ n) {x y : Slot k}
    (e : p.row g i x = p.row g j y) : i = j ∧ x = y := by
  have t := congrArg p.h e
  rw [p.height g i u,p.height g j v] at t
  have ij : i = j := by split_ifs at t <;> omega
  subst j
  refine ⟨rfl,?_⟩
  rcases x with ⟨b,a⟩
  rcases y with ⟨c,d⟩
  cases b <;> cases c
  · rw [p.at_upper g i u,p.at_upper g i u] at e
    exact Prod.ext rfl ((p.front g i u).inject g e)
  · simp at t
  · simp at t
  rw [p.at_lower g i u,p.at_lower g i u] at e
  exact Prod.ext rfl ((p.front g i u).unique e)

def frame : Frame G (Fin k) where
  side := p.caps
  src t := if t.1 then p.initial.behind t.2 else (p.front g n le_rfl).ahead t.2
  dst t := if t.1 then p.initial.l t.2 else (p.front g n le_rfl).r t.2
  near := by
    rintro ⟨b,i⟩
    cases b
    · exact .inr ((p.front g n le_rfl).next_h _)
    exact .inl (p.initial.prev_h _)
  far := by
    rintro ⟨b,i⟩
    cases b
    · have a := p.clear g n le_rfl (false,i)
      rw [at_upper p g n le_rfl] at a
      exact a
    have a := p.clear g 0 (Nat.zero_le _) (true,i)
    rw [at_lower p g 0 (Nat.zero_le _)] at a
    exact a
  edge := by
    rintro ⟨b,i⟩
    cases b
    · exact ((p.front g n le_rfl).lead i).symm
    exact (p.initial.trail i).symm
  unique := by
    rintro ⟨b,i⟩ ⟨c,j⟩ _ e
    cases b <;> cases c
    · exact Prod.ext rfl ((p.front g n le_rfl).inject g e)
    · have h := congrArg p.h
        (show (p.front g n le_rfl).r i = p.initial.l j from e)
      rw [Front.upper,Front.level] at h; omega
    · have h := congrArg p.h
        (show p.initial.l i = (p.front g n le_rfl).r j from e)
      rw [Front.level,Front.upper] at h; omega
    exact Prod.ext rfl (p.initial.unique e)
  cover := by
    intro x y a b e
    have u := p.slope e
    have v := p.slope e.symm
    have z := p.bound y
    change ¬(p.h y = 0 ∨ p.h y = 2*n + 3) at b
    rcases a with l|l
    · obtain ⟨i,rfl⟩ := (p.initial.lower y).mp (by omega)
      exact ⟨(true,i),p.initial.behind_unique g i x e.symm l,rfl⟩
    let r := p.front g n le_rfl
    obtain ⟨i,rfl⟩ := (r.cover g y).mp (by omega)
    exact ⟨(false,i),r.advance_unique g i x e.symm l,rfl⟩

end Profile

end Zigzag

end
end FourColor.Augment.Local.Port.Height
