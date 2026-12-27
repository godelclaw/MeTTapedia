import MettapediaFourColor.LocalPortFloodOnward

/-!
# A forest of exterior incidences suffices at every size
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

/-- The order concerns only the anchors, the live vertices of S.
Two later anchors may be visible through the same vertex. -/
def Gate (H : SimpleGraph W) (S : Set W) (Y : Finset W)
    (level : W → ℕ) (a i : W) :=
  i ∈ Y ∧ H.Adj a i ∧ ∃ b, H.Adj i b ∧ b ≠ a ∧ Pin S Y b ∧ level a ≤ level b

def Ranked (H : SimpleGraph W) (S : Set W) (Y : Finset W) :=
  ∃ level : W → ℕ, ∀ a, Pin S Y a → ∀ i j,
    Gate H S Y level a i → Gate H S Y level a j → i = j

variable {S : Set W} {U Y : Finset W}

theorem obstruction (row : Around H) (apart : Apart H S U)
    (entry : Entry H S U) (single : Single H S U)
    (sub : U ⊆ Y) (quiet : ∀ i, i ∉ Y → ¬OpenAt H S U i)
    (live : ∃ a, AtRisk H S U a) : ¬Ranked H S Y := by
  classical
  rintro ⟨level,one⟩
  let T := U.filter (AtRisk H S U)
  have ex : T.Nonempty := by
    obtain ⟨a,t⟩ := live
    exact ⟨a,Finset.mem_filter.mpr ⟨t.1.1,t⟩⟩
  obtain ⟨a,ha,low⟩ := Finset.exists_min_image T level ex
  have risk := (Finset.mem_filter.mp ha).2
  have up {r} (s : AtRisk H S U r) : Pin S Y r := ⟨sub s.1.1,s.1.2⟩
  have next (z) (f : z = a ∨ z ∉ U ∧ OpenAt H S U z) :
      ∃ i, i ≠ z ∧ (i ∉ U ∧ OpenAt H S U i) ∧ Gate H S Y level a i := by
    obtain ⟨i,b,e,n,d,m,k,h,t⟩ := risk.onward row apart entry single f
    exact ⟨i,n,⟨d,m⟩,Classical.byContradiction (fun w => quiet i w m),e,b,k,h,up t,
      low b (Finset.mem_filter.mpr ⟨t.1.1,t⟩)⟩
  obtain ⟨i,_,d,p⟩ := next a (.inl rfl)
  obtain ⟨j,n,_,q⟩ := next i (.inr d)
  exact n (one a (up risk) j i q p)

end Flood

end
end FourColor.Augment.Local.Port.Height
