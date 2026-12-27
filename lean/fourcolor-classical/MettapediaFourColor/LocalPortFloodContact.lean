import MettapediaFourColor.LocalPortFloodBridge

/-!
# Crossing exterior contacts with separated endpoints
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open FourColor.Augment.Local.Port.Wheel
variable {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k} {v w h : W}

omit [NeZero k] in
theorem Bridge.flip (f : Bridge H (Wheel.core H h) z i j) :
    Bridge H (Wheel.core H h) z j i := by
  obtain ⟨v,m,l,r⟩ := f
  exact ⟨v,m,r,l⟩

theorem crossing_contacts (g : Band H (Wheel.core H h) z) (pl : PlanarCuts (Wheel.puncture H h) z)
    (u : i < j) (t : j < l) (s : l < r)
    (out : v ∉ Wheel.core H h) (a : H.Adj (z i) v) (b : H.Adj (z l) v)
    (off : w ∉ Wheel.core H h) (c : H.Adj (z j) w) (d : H.Adj (z r) w)
    (ir : ¬ H.Adj (z i) (z r)) (jl : ¬ H.Adj (z j) (z l)) :
    v = w :=
  crossing_paths pl u t s g.inj ⟨g.outer _,out,a⟩ ⟨g.outer _,out,b⟩
    ⟨g.outer _,off,c⟩ ⟨g.outer _,off,d⟩
    (fun e => jl (e ▸ b.symm)) (fun e => ir (e ▸ a))
    (fun e => ir (e ▸ d.symm)) (fun e => jl (e ▸ c))

theorem noncrossing_contacts (g : Band H (Wheel.core H h) z)
    (pl : PlanarCuts (Wheel.puncture H h) z)
    (u : i < j) (t : j < l) (s : l < r)
    (ir : ¬ H.Adj (z i) (z r)) (jl : ¬ H.Adj (z j) (z l))
    (one : Bridge H (Wheel.core H h) z i l) (two : Bridge H (Wheel.core H h) z j r) :
    Bridge H (Wheel.core H h) z i r := by
  obtain ⟨v,out,a,b⟩ := one
  obtain ⟨w,off,c,d⟩ := two
  obtain rfl := crossing_contacts g pl u t s out a b off c d ir jl
  exact ⟨v,out,a,d⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
