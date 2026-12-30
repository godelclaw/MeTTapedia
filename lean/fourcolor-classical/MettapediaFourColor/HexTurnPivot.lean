import MettapediaFourColor.HexTurnSignals
import MettapediaFourColor.HexTurnJointHits

/-!
# One branching vertex and two opposing odd circuits
-/
namespace FourColor.HexTurn
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open FourColor.Augment.Local.Port.Wheel.Parallel
open FourColor.Augment.Local.Port.Dual.Moment
open FourColor.Augment.Local.Port.Dual
open Fin.NatCast
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {l r p q : V → F2} {x y u v : V} {z : Fin 5 → V} {c : F2}

/-- All other changes meet this vertex along edges with unequal flanks. -/
def Pivot (R : Data G) (l r : V → F2) (x : V) :=
  Mark l r x ∧ ∀ ⦃y⦄, Mark l r y → y ≠ x → G.Adj x y ∧ ¬ EqualSides R r x y

theorem Infer.beside {seed : V → F2 → Prop} (d : Infer G seed x c)
    (a : G.Adj x y) (b : G.Adj y u) (f : G.Adj u x)
    (e : Infer G seed u c) {i : F2} (n : c ≠ i) : Infer G seed y i :=
  .third f a b e d n

variable [G.LocallyFinite] [Finite V] (geo : WheelGeometricDomain.Data R)
  (h : Web G l r) (hub : Pivot R l r x)
include geo h hub

/-- Decide the overlap once. Every other marked vertex is forced by
one triangle incident to the overlap and an unchanged flank. -/
theorem Web.propagation (w : V → F2) (s : WeakField G w)
    (agree : ∀ i, l i = r i → w i = r i) (i : V) :
    Infer G (Pin (Mark l r) l x (w x)) i (w i) := by
  let seed := Pin (Mark l r) l x (w x)
  have pick : Infer G seed x (w x) := .start (.inr ⟨rfl,rfl⟩)
  have keep (j) (f : l j = r j) : Infer G seed j (w j) :=
    .start (.inl ⟨fun d => d f,f.trans (agree j f).symm⟩)
  by_cases k : i = x
  · subst i
    exact pick
  by_cases di : Mark l r i
  · obtain ⟨e,sep⟩ := hub.2 di k
    let _ : NeZero (G.degree x) :=
      ⟨(lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree x)).ne'⟩
    obtain ⟨z,o,rfl⟩ := RimAt.around geo (k := G.degree x) rfl e
    have front : G.Adj (z 0) (z 1) := by simpa only [zero_add] using o.edge geo.triangular 0
    have back : G.Adj (z 0) (z (-1)) := by
      simpa only [neg_add_cancel] using (o.edge geo.triangular (-1)).symm
    have a := h.fixed hub.1 di e front (o.spoke 1)
    have b := h.fixed hub.1 di e back (o.spoke (-1))
    have opp : w (z (-1)) ≠ w (z 1) := by
      rw [agree _ b,agree _ a]
      exact fun q => sep ((flanks o 0).mpr (by simpa only [zero_sub,zero_add] using q))
    have force ⦃j⦄ (f : l j = r j) (u : G.Adj (z 0) j) (v : G.Adj x j)
        (eq : w x = w j) : Infer G seed (z 0) (w (z 0)) :=
      pick.beside e u v.symm (eq.symm ▸ keep j f)
        (fun q => s e u v.symm q (q.symm.trans eq))
    exact (one_of_two opp (w x)).elim
      (force b back (o.spoke (-1))) (force a front (o.spoke 1))
  exact keep i (Classical.byContradiction di)

/-- With one pivot and its forced branches, the only obstruction to
a common colouring is a pair of odd circuits on opposite palettes. -/
theorem Web.pivot_iff (a : HalfField G l 0) (b : HalfField G r 1) :
    ¬ Reserved G (Mark l r) l ↔ OddCircuit G (Bits l) 1 ∧ OddCircuit G (Bits r) 0 := by
  constructor
  · intro no
    rw [unshaded h.s,unshaded h.t]
    constructor
    · intro k
      obtain ⟨p,hp,e⟩ := a.complete k
      exact no ⟨p,hp,fun j _ => e j⟩
    intro k
    obtain ⟨p,hp,e⟩ := k.complete b
    exact no ⟨p,hp,fun j v => (e j).trans (Classical.byContradiction fun t => v (Ne.symm t))⟩
  rintro ⟨u,v⟩
  apply fork_blocks (x := x)
  intro d
  rcases one_of_two hub.1 d with e|e
  · rw [e]
    refine ⟨1,u.mono ?_⟩
    intro i f
    exact (show l i = 1 from f) ▸ h.propagation geo hub l h.s (fun _ q => q) i
  rw [e]
  refine ⟨0,v.mono ?_⟩
  intro i f
  exact (show r i = 0 from f) ▸ h.propagation geo hub r h.t (fun _ _ => rfl) i

end
end FourColor.HexTurn
