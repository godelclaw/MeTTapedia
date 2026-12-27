import MettapediaFourColor.LocalPortFloodLarge

/-!
# An obstruction among high vertices has two distinct gateways at every vertex
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {S : Set W} {U Y : Finset W} {a b d v : W}

variable [H.LocallyFinite]

def Border (H : SimpleGraph W) (Y : Finset W) (i : W) :=
  ∃ x ∉ Y, H.Adj i x

def Tight (H : SimpleGraph W) (S : Set W) (Y U : Finset W) :=
  ∀ b, Pin S Y b → OpenAt H (watch H S U) U b →
    ∀ i ∈ Y, H.Adj b i → i ∉ U → Border H Y i

def ExitVia (H : SimpleGraph W) (S : Set W) (Y X : Finset W) (a i : W) :=
  i ∈ Y ∧ H.Adj a i ∧ ∃ b, H.Adj i b ∧ b ≠ a ∧
    ((Pin S Y b ∧ (H.Adj a b ∨ Border H Y i)) ∨ b ∈ X)

/-- The vertices of X lie outside the hole and its protected anchors.
The two gateways can lead to the same endpoint. -/
def Barricade (H : SimpleGraph W) [H.LocallyFinite] (S : Set W) (Y X : Finset W) :=
  X.Nonempty ∧ ∀ a ∈ X, a ∈ Y ∧ a ∉ S ∧ 7 ≤ H.degree a ∧
    ∃ i j, i ≠ j ∧ ExitVia H S Y X a i ∧ ExitVia H S Y X a j

def Clear (H : SimpleGraph W) [H.LocallyFinite] (S : Set W) (Y : Finset W) :=
  ¬∃ X, Barricade H S Y X

variable [Fintype W]

theorem loss_or_barricade (row : Around H) (sub : shore H U ⊆ Y)
    (hard : Stalled H S U) (quiet : ∀ i, i ∉ Y → ¬OpenAt H S U i)
    (tight : Tight H S Y (shore H U)) :
    Single H S (shore H U) ∨ ∃ X, Barricade H S Y X := by
  classical
  by_cases free : Single H S (shore H U)
  · exact .inl free
  obtain ⟨b,t⟩ := not_not.mp (mt shore_loss.mpr free)
  let X := Finset.univ.filter (Block H S (shore H U))
  have mem {i} : i ∈ X ↔ Block H S (shore H U) i := by simp [X]
  right
  refine ⟨X,⟨b,mem.mpr t⟩,?_⟩
  intro a m
  have p := mem.mp m
  refine ⟨sub p.1,p.2.1,p.large hard,?_⟩
  have step (d) (avoid : d = a ∨ d ∉ shore H U) :
      ∃ i, i ≠ d ∧ i ∉ shore H U ∧ ExitVia H S Y X a i := by
    obtain ⟨i,n,e,k,v,h,u,⟨l,r⟩,why⟩ := p.leads row (fun _ => edge_shore) (p.neighbour hard) avoid
    have y : i ∈ Y := by
      by_contra o
      exact quiet i o ⟨a,e.symm,p.actual,p.2.1⟩
    refine ⟨i,n,k,y,e,v,h,u,?_⟩
    rcases r with f|f
    · have pin : Pin S Y v := ⟨sub l,f⟩
      exact .inl ⟨pin,why.imp_right fun o => tight v pin o i y h.symm k⟩
    exact .inr (mem.mpr f)
  obtain ⟨i,_,x,f⟩ := step a (.inl rfl)
  obtain ⟨j,n,_,g⟩ := step i (.inr x)
  exact ⟨j,i,n,g,f⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
