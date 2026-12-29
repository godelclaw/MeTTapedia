import MettapediaFourColor.LocalPortBinaryFiber

/-!
# Odd paths carrying the same edge difference
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- A nonempty odd walk. The predicate on its steps need not be symmetric. -/
inductive OddPath (K : SimpleGraph V) (E : V → V → Prop) : V → V → Prop
  | edge {s t} (e : K.Adj s t) (h : E s t) : OddPath K E s t
  | join {s u v t} (l : OddPath K E s u) (m : OddPath K E u v) (r : OddPath K E v t) :
      OddPath K E s t

variable {E : V → V → Prop} {s t : V}

theorem OddPath.cross (w : OddPath K E s t) {Z : V → F2}
    (cut : ∀ ⦃i j⦄, K.Adj i j → E i j → Z i ≠ Z j) : Z s ≠ Z t := by
  induction w with
  | edge e h => exact cut e h
  | join _ _ _ l m r =>
    exact (show ∀ x y v w : F2, x ≠ y → y ≠ v → v ≠ w → x ≠ w by decide +kernel)
      _ _ _ _ l m r

theorem OddPath.reach (w : OddPath K E s t) {Z : V → F2}
    (same : ∀ ⦃i j⦄, K.Adj i j → E i j → Z i = Z j) :
    (graph K Z).Reachable s t := by
  induction w with
  | edge e h => exact (show (graph K Z).Adj _ _ from ⟨e,same e h⟩).reachable
  | join _ _ _ l m r => exact (l.trans m).trans r

theorem OddPath.substitute (w : OddPath K E s t) {f : V → U} {D : U → U → Prop}
    (step : ∀ ⦃i j⦄, K.Adj i j → E i j → OddPath J D (f i) (f j)) :
    OddPath J D (f s) (f t) := by
  induction w with
  | edge e h => exact step e h
  | join _ _ _ l m r => exact .join l m r

/-- A linear reading of old binary fields on an enlarged graph.
Each new edge reads one old edge difference, and along a specified
odd walk over each old edge that difference is repeated unchanged. -/
structure Spread (H : SimpleGraph W) (K : SimpleGraph V) where
  keep : W → V
  send : (W → F2) → V → F2
  plus : ∀ X Y, send (X+Y) = send X + send Y
  back : ∀ X i, send X (keep i) = X i
  edge : ∀ ⦃s t⦄, K.Adj s t → ∃ i j, H.Adj i j ∧
    ∀ X, send X s + send X t = X i + X j
  walk : ∀ ⦃i j⦄, H.Adj i j →
    OddPath K (fun s t => ∀ X, send X s + send X t = X i + X j) (keep i) (keep j)

namespace Spread

def ident (H : SimpleGraph W) : Spread H H where
  keep := id
  send := id
  plus _ _ := rfl
  back _ _ := rfl
  edge i j e := ⟨i,j,e,fun _ => rfl⟩
  walk _ _ e := .edge e fun _ => rfl

def thenSpread (A : Spread H K) (B : Spread K J) : Spread H J where
  keep := B.keep ∘ A.keep
  send := B.send ∘ A.send
  plus X Y := by simp only [Function.comp_apply,A.plus,B.plus]
  back X i := by simp only [Function.comp_apply,B.back,A.back]
  edge s t e := by
    obtain ⟨u,v,h,st⟩ := B.edge e
    obtain ⟨i,j,g,uv⟩ := A.edge h
    exact ⟨i,j,g,fun X => (st (A.send X)).trans (uv X)⟩
  walk i j e := (A.walk e).substitute (f := B.keep) fun _ _ h equal =>
    (B.walk h).substitute (f := id) fun _ _ g eq =>
      .edge g fun X => (eq (A.send X)).trans (equal X)

end Spread

end
end FourColor.Augment.Local.Port.Vertex.Widen
