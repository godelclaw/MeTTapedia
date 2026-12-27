import MettapediaFourColor.LocalPortFloodResidual

/-!
# Two crossing two-edge paths have one middle vertex
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k} {v w : W}

/-- The four rim positions need not be consecutive. The paths may run
along the perimeter, provided no endpoint lies on the other path. -/
theorem crossing_paths (pl : PlanarCuts J z) (u : i < j) (t : j < l) (s : l < r)
    (inj : Function.Injective z)
    (a : J.Adj (z i) v) (b : J.Adj (z l) v)
    (c : J.Adj (z j) w) (d : J.Adj (z r) w)
    (vj : v ≠ z j) (vr : v ≠ z r) (wi : w ≠ z i) (wl : w ≠ z l) :
    v = w := by
  by_contra miss
  let f (x : W) : Ink := if x = z i ∨ x = z l ∨ x = v then (0,0) else (0,1)
  have p : f (z i) = (0,0) := ite_eq_left (.inl rfl)
  have q : f (z l) = (0,0) := ite_eq_left (.inr (.inl rfl))
  have m : f v = (0,0) := ite_eq_left (.inr (.inr rfl))
  have h : f (z j) = (0,1) :=
    ite_eq_right (by simp only [not_or]; exact ⟨inj.ne u.ne',inj.ne t.ne,vj.symm⟩)
  have n : f (z r) = (0,1) :=
    ite_eq_right (by
      simp only [not_or]
      exact ⟨inj.ne ((u.trans t).trans s).ne',inj.ne s.ne',vr.symm⟩)
  have k : f w = (0,1) := ite_eq_right (by simp only [not_or]; exact ⟨wi,wl,Ne.symm miss⟩)
  obtain ⟨g,flat,clash⟩ := split pl u t s (a := 0) (p := f) (by rw [p,h]; decide)
  rcases clash with x|x
  · exact x ((flat a (by rw [p,m])).trans (flat b (by rw [q,m])).symm)
  exact x ((flat c (by rw [h,k])).trans (flat d (by rw [n,k])).symm)

end Flood

end
end FourColor.Augment.Local.Port.Height
