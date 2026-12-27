import MettapediaFourColor.LocalPortFloodClusteredGain

/-!
# Sites far from close pairs of large faces
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

variable [H.LocallyFinite] {a : W} {n : ℕ}

/-- A large face within the given radius has no second large face
within five steps of itself. Large faces farther away may be adjacent. -/
def FarClusters (H : SimpleGraph W) [H.LocallyFinite] (n : ℕ) (a : W) :=
  ∀ v, 7 ≤ H.degree v → (∃ r : H.Walk a v, r.length ≤ n) → ExceptBall H v 5 v

def NearCluster (H : SimpleGraph W) [H.LocallyFinite] (n : ℕ) (a : W) :=
  ∃ v w, v ≠ w ∧ 7 ≤ H.degree v ∧ 7 ≤ H.degree w ∧
    (∃ r : H.Walk a v, r.length ≤ n) ∧ ∃ s : H.Walk v w, s.length ≤ 5

theorem near_cluster_iff : NearCluster H n a ↔ ¬FarClusters H n a := by
  constructor
  · rintro ⟨v,w,t,h,k,e,r⟩ f
    exact not_except_iff.mpr ⟨w,t.symm,k,r⟩ (f v h e)
  intro no
  unfold FarClusters at no
  push Not at no
  obtain ⟨v,h,e,q⟩ := no
  obtain ⟨w,t,k,r⟩ := not_except_iff.mp q
  exact ⟨v,w,t.symm,h,k,e,r⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
