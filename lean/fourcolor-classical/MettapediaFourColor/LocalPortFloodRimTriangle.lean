import MettapediaFourColor.LocalPortFloodOutward

/-!
# Every rim edge has an exterior triangle
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port.Wheel
open EvenWheelBoundaryReading Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {n k : ℕ} [NeZero k] [Finite W] [H.LocallyFinite] {R : Data H}
  (geo : WheelGeometricDomain.Data R) (d : H.Dart)
  (deg : H.degree d.fst = n + 5) {L : Layout n k}
  (s : ∀ i : Index n, H.degree (petal R d (-i)) = L.width i + 4)
  (ord : L.Ordered)

local notation "rim" => L.z geo d deg s ord
local notation "hole" => Wheel.core H d.fst

def SinglePetal (L : Layout n k) :=
  ∀ i j, Near i j → ∀ b c, L.Joined b i → L.Joined b j → L.Joined c i → L.Joined c j → b = c

theorem rim_triangle (twice : Twice H) (single : SinglePetal L) :
    OutsideEdge H hole rim := by
  intro i j e
  have B : Band H hole rim := band geo d deg s ord
  have seen {b : Index n} {l : Fin k} (a : H.Adj (petal R d (-b)) (rim l)) :
      L.Joined b l := by
    obtain ⟨t,h⟩ := L.seen geo d deg s ord b a (B.outer l)
    exact ⟨t,L.separate geo d deg s ord h⟩
  have name {u : W} (a : H.Adj (rim i) u) (b : H.Adj (rim j) u) (m : u ∈ hole) :
      ∃ c, L.Joined c i ∧ L.Joined c j ∧ petal R d (-c) = u := by
    rcases m with eq|h
    · exact (B.outer i (.inr (eq ▸ a.symm))).elim
    obtain ⟨c,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic deg h
    refine ⟨-c,seen ?_,seen ?_,?_⟩ <;> rw [neg_neg]
    · exact a.symm
    · exact b.symm
    · rfl
  obtain ⟨u,v,n,a,b,x,y⟩ := twice (B.edge e)
  by_cases hu : u ∈ hole
  · refine ⟨v,fun hv => ?_,x,y⟩
    obtain ⟨c,l,r,p⟩ := name a b hu
    obtain ⟨t,f,g,q⟩ := name x y hv
    rw [single i j e c t l r f g] at p
    exact n (p.symm.trans q)
  exact ⟨u,hu,a,b⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
