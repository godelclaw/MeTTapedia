import MettapediaFourColor.LocalPortZigzagCut

/-!
# Geometric supply of a joint repair on an arbitrary zigzag belt
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Zigzag
open Rails

variable {V : Type} {G : SimpleGraph V} {k n : ℕ} {C : Frame G (Fin k)}

namespace Belt
variable [Fintype V] [DecidableRel G.Adj]

def enlarge (h : Belt C (n + 1)) (g : Geometry G) : Extend C (h.advance g) where
  toHoop := h.first
  beyond := h.fresh 0 (Nat.zero_le _)
  growth _ := Iff.rfl
  enter i := ⟨rfl,h.start i⟩
  leave _ := ⟨rfl,rfl⟩
  farCap _ := ⟨rfl,rfl⟩

def tail (h : Belt C (n + 1)) (g : Geometry G) : Belt (h.advance g) n where
  width := h.width
  row j := h.row (j+1)
  distinct := fun i j _ _ e =>
    let w := h.distinct (Nat.succ_le_succ i) (Nat.succ_le_succ j) e
    ⟨Nat.succ.inj w.1,w.2⟩
  fresh i u := h.beyond (Nat.succ_pos i) (Nat.succ_le_succ u)
  all x := by
    rcases h.all x with v|⟨j,l,t,rfl⟩
    · exact .inl (.inl v)
    cases j
    · exact .inl (.inr ⟨t,rfl⟩)
    exact .inr ⟨_,Nat.le_of_succ_le_succ l,t,rfl⟩
  start _ := rfl
  stop := h.stop
  pair i l := h.pair (i+1) (Nat.succ_le_succ l)
  turn i l := h.turn (i+1) (Nat.succ_le_succ l)
  wire i l := h.wire (i+1) (Nat.succ_lt_succ l)

theorem stack (h : Belt C n) (g : Geometry G) : Stack C (n + 1) := by
  induction n generalizing C with
  | zero => exact .last h.last
  | succ n ih => exact .step (h.enlarge g) (ih (h.tail g))

theorem colour (h : Belt C n) (g : Geometry G) (p : Apart C)
    (wide : 5 ≤ k) (long : k * (k - 1) ≤ n + 1)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : TaitColorable G :=
  (h.stack g).colour g p wide long one

theorem gain (h : Belt C n) (g : Geometry G) (p : Apart C)
    (wide : 5 ≤ k) (long : k * (k - 1) ≤ n + 1)
    (one : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
    {q : V → F2} {D : Finset V} (a : Narrow G q D) : ∃ v, Better G q v :=
  (h.stack g).gain g p wide long one a

end Belt

end Zigzag

end
end FourColor.Augment.Local.Port.Height
