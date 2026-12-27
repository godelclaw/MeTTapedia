import MettapediaFourColor.LocalPortFloodFill

/-!
# A geometric test on the boundary of a connected hole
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


def Near (a b : Fin k) := a + 1 = b ∨ b + 1 = a
theorem Near.flip (e : Near a b) : Near b a := Or.symm e

def Arc (a b : Fin k) := ∃ i, Near a i ∧ Near b i

/-- Each triangle at a removed vertex with two outside neighbours
uses consecutive boundary positions. Other exterior edges are allowed. -/
structure Band (H : SimpleGraph W) (K : Set W) (z : Fin k → W) : Prop where
  inj : Function.Injective z
  outer : ∀ i, z i ∉ K
  edge : ∀ ⦃i j⦄, Near i j → H.Adj (z i) (z j)
  covers : ∀ ⦃r v⦄, r ∈ K → H.Adj r v → v ∉ K → ∃ j, z j = v
  short : ∀ ⦃r i j⦄, r ∈ K → H.Adj r (z i) → H.Adj r (z j) →
    H.Adj (z i) (z j) → Near i j

def Support (K : Set W) (z : Fin k → W) (T : Fin k → Prop) : Set W :=
  K ∪ {v | ∃ i, T i ∧ z i = v}

def Ports (K : Set W) [Fintype W] : Finset W := Finset.univ.filter (· ∉ K)

theorem port_iff [Fintype W] : v ∈ Ports K ↔ v ∉ K := by simp [Ports]

theorem Band.pinned (g : Band H K z) : z i ∈ Support K z T ↔ T i := by
  constructor
  · intro p
    obtain ⟨j,h,e⟩ := p.resolve_left (g.outer _)
    exact g.inj e ▸ h
  exact fun h => .inr ⟨i,h,rfl⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
