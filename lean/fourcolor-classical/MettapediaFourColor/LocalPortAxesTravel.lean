import MettapediaFourColor.LocalPortAxesSwitch
import MettapediaFourColor.StraightFiveMoves

/-!
# Three whole-component exchanges suffice for either of two axes
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Axes

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

theorem prepend {r : W → Ink} {n} (e : Vertex.Step H p q) (path : Straight.Window.Travel H q n r) :
    Straight.Window.Travel H p (n+1) r := by
  induction path with
  | start => exact .tail .start e
  | tail _ step ih => exact .tail ih step

theorem reach_zero (disk : Divides H z) (edges : Edges H z) (ok : Vertex.Proper H p)
    {m : ℕ} (limit : cost (p ∘ z) ≤ m) :
    ∃ n q, n ≤ m ∧ Straight.Window.Travel H p n q ∧ Done (q ∘ z) := by
  induction m generalizing p with
  | zero => exact ⟨0,p,le_rfl,.start,(zero _).mp (Nat.eq_zero_of_le_zero limit)⟩
  | succ m ih =>
    by_cases h : Done (p ∘ z)
    · exact ⟨0,p,Nat.zero_le _,.start,h⟩
    obtain ⟨q,e,lt⟩ := descend disk edges ok h
    obtain ⟨n,r,b,path,t⟩ := ih (Vertex.route_proper ok (.single e)) (by omega)
    exact ⟨n+1,r,Nat.succ_le_succ b,prepend e path,t⟩

/-- The two axes are through sites 0,3 and 1,4. The last field
either omits a colour or agrees on both pairs for a single axis. -/
theorem three (disk : Divides H z) (edges : Edges H z) (ok : Vertex.Proper H p) :
    ∃ n q, n ≤ 3 ∧ Straight.Window.Travel H p n q ∧ Vertex.Proper H q ∧ Done (q ∘ z) := by
  obtain ⟨n,q,b,t,g⟩ := reach_zero disk edges ok (bound _)
  exact ⟨n,q,b,t,Vertex.route_proper ok t.route,g⟩

end Axes

end
end FourColor.Augment.Local.Port.Dual.Moment
