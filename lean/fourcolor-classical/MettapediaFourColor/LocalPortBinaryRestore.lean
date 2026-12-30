import MettapediaFourColor.LocalPortBinaryDistance
import MettapediaFourColor.LocalPortChamberCross

/-!
# Kempe classes under adding edges
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

variable {K : SimpleGraph W} {S T : Finset (W → Ink)}

theorem Rounds.weaken (sub : H ≤ K) (ex : Rounds K n p q) : Rounds H n p q := by
  induction n generalizing p with
  | zero => exact (show p = q from ex)
  | succ n ih =>
    obtain ⟨a,r,⟨nz,h,w⟩,b⟩ := ex
    exact ⟨a,r,⟨nz,fun ⦃_ _⦄ ij => h (sub ij),w⟩,ih b⟩

namespace Restore

theorem along (c : Moment.Closed H S) (hp : p ∈ S) (r : Vertex.Route H p q) : q ∈ S := by
  induction r with
  | refl => exact hp
  | tail _ e ih => exact c.step _ ih _ e

/-- All assignments of a closed family that survive the new edges.
The vertex set, including unused isolated sites, stays the same. -/
def keep (K : SimpleGraph W) (S : Finset (W → Ink)) := by
  classical
  exact S.filter (Vertex.Proper K)

theorem mem : p ∈ keep K S ↔ p ∈ S ∧ Vertex.Proper K p := by
  classical
  exact Finset.mem_filter

theorem twice (sub : H ≤ K) (S : Finset (W → Ink)) :
    keep K (keep H S) = keep K S := by
  ext p
  simp only [mem]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun ⦃_ _⦄ e => h.2 (sub e)⟩,h.2⟩⟩

/-- On deleting edges a component can split. A whole phase using
that component still acts by a sequence of legal switches. -/
theorem closed [Finite W] (sub : H ≤ K) (c : Moment.Closed H S) :
    Moment.Closed K (keep K S) where
  good _ h := (mem.mp h).2
  step p hp q e := by
    obtain ⟨h,ok⟩ := mem.mp hp
    obtain ⟨n,t⟩ := collect ok (q := q) (.single e)
    exact mem.mpr ⟨along c h ((t.weaken sub).route (c.good p h)),t.endpoints ok⟩

end Restore

end
end FourColor.Augment.Local.Port.Vertex.Binary
