import MettapediaFourColor.LocalPortFloodGap

/-!
# The anchored exterior before excluding accidental equalities
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable {k : ℕ} [NeZero k] {K : Set W} {z : Fin k → W} {T : Fin k → Prop}
  {a b i : Fin k} {r s v : W}
variable [Fintype W] [H.LocallyFinite] {h : Fin k → ℕ}

theorem Band.initial (g : Band H K z) (pl : Disks H) (con : H.Connected)
    (row : Around H) (dual : Twice H) (sq : Square H) (ac : Across H)
    (low : ∀ i ∈ Ports K, i ∉ Support K z T → H.degree i ≤ 6)
    (net : Linked H K) (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (pair : ∀ i ∈ K, ∃ j ∈ K, H.Adj i j)
    (sep : Sparse H z T) (start : Release H K z T)
    (short : Short H K z T) (rank : Order T h) :
    ∃ p, Holds H (Support K z T) (Ports K) p := by
  have seed {i} (m : i ∈ K) : Inward H (Ports K) i := by
    obtain ⟨j,n,e⟩ := pair i m
    exact ⟨mt port_iff.mp (not_not.mpr m),j,mt port_iff.mp (not_not.mpr n),e⟩
  have back (a) (s : Pin (Support K z T) (Ports K) a) :
      ∃ w, H.Adj a w ∧ Inward H (Ports K) w := by
    obtain ⟨i,_,rfl⟩ := unpin s
    obtain ⟨t,m,e⟩ := inside i
    exact ⟨t,e,seed m⟩
  obtain ⟨x,m,_⟩ := inside 0
  exact fill pl con row dual low (extend_link net inside T) sep.apart
    (seed m) back (g.launch start low) (g.rank sq ac sep short rank)

end Flood

end
end FourColor.Augment.Local.Port.Height
