import MettapediaFourColor.LocalPortHaloOpen

/-!
# A chain of cylindrical blocks capped at the two ends

Adjacent blocks meet along a fresh antiprism belt. The left C row
of one block sees the right C row of the previous block in exactly
the order of the U rows. We include the two poles only once.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place
variable {k : ℕ}

abbrev Node (k : ℕ) (I : Type) := Bool ⊕ Fin (k + 1) × Bool × Fin 6 × I

def site (j : Fin (k + 1)) (b : Bool) : Place I → Node k I
  | .pole => .inl b
  | .u i => .inr (j,b,0,i)
  | .x i => .inr (j,b,1,i)
  | .y i => .inr (j,b,2,i)
  | .q i => .inr (j,b,3,i)
  | .r i => .inr (j,b,4,i)
  | .c i => .inr (j,b,5,i)

def point (j : Fin (k + 1)) (a : Site I) := site j a.1 a.2

def allowed (j : Fin (k + 1)) (a : Site I) :=
  a.2 = pole → j = (if a.1 then Fin.last k else 0)

inductive Span (s : Equiv.Perm I) (k : ℕ) : Node k I → Node k I → Prop
  | localEdge (j : Fin (k + 1)) {a b} (e : Rail s a b) (x : allowed j a) (y : allowed j b) :
    Span s k (point j a) (point j b)
  | link (j : Fin k) (i : I) :
    Span s k (site j.succ false (c i)) (site j.castSucc true (c i))
  | skew (j : Fin k) (i : I) :
    Span s k (site j.succ false (c (s i))) (site j.castSucc true (c i))

def chain (s : Equiv.Perm I) (k : ℕ) : SimpleGraph (Node k I) where
  Adj a b := a ≠ b ∧ (Span s k a b ∨ Span s k b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def rowAt (t : Fin 6) (i : I) : Place I :=
  ![u i, x i, y i, q i, r i, c i] t

def project : Node k I → Site I
  | .inl b => (b,pole)
  | .inr (_,b,t,i) => (b,rowAt t i)

theorem at_point (j : Fin (k + 1)) (a : Site I) : project (point j a) = a := by
  rcases a with ⟨b,v⟩
  cases v <;> rfl

theorem internal (move : ∀ i, s i ≠ i) (j : Fin (k + 1)) {a b}
    (e : Rail s a b) (l : a.2 ≠ pole) (r : b.2 ≠ pole) :
    (chain s k).Adj (point j a) (point j b) := by
  refine ⟨?_,.inl (.localEdge j e (fun h => (l h).elim) (fun h => (r h).elim))⟩
  intro eq
  have := congrArg project eq
  rw [at_point,at_point] at this
  exact (e.edge move).ne this

def takeSet (z : Node k I) := marked (project z)

theorem takes {a b} (h : (chain s k).Adj a b) : takeSet a + takeSet b ≤ 1 := by
  have f : ∀ {i j}, Span s k i j → takeSet i + takeSet j ≤ 1 := by
    intro i j e
    cases e with
    | link | skew => exact Nat.zero_le 1
    | localEdge j e _ _ =>
      unfold takeSet
      rw [at_point,at_point]
      cases e with
      | disk _ r => exact standard s r
      | cross | diag => exact Nat.zero_le 1
  exact h.2.elim f (fun e => by rw [add_comm]; exact f e)
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
