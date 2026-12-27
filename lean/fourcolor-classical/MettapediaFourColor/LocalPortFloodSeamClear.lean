import MettapediaFourColor.LocalPortFloodPass

/-!
# An order along the perimeter alone rules out surviving seams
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
  {a b i : Fin k} {r s v : W} {U : Finset W} {S : Set W}
variable [H.LocallyFinite] [Fintype W]

theorem Band.seam_clear (g : Band H K z) (row : Around H) (dual : Twice H)
    (low : ∀ i, H.degree i ≤ 6) (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (sub : U ⊆ Ports K) (single : Single H (Support K z T) U)
    (gone : ∀ i, ¬T i → z i ∉ U)
    (apart : Apart H (Support K z T) U) (entry : Entry H (Support K z T) U)
    (quiet : ∀ i ∈ K, ¬OpenAt H (Support K z T) U i)
    {h : Fin k → ℕ} (rank : Order T h) : ¬∃ x, AtRisk H (Support K z T) U x := by
  classical
  let S := Support K z T
  have up {r} (s : AtRisk H S U r) : Pin S (Ports K) r := ⟨sub s.1.1,s.1.2⟩
  rintro ⟨x,p⟩
  obtain ⟨i,_,rfl⟩ := unpin (up p)
  let A := Finset.univ.filter (fun a => AtRisk H S U (z a))
  have mem {b} : AtRisk H S U (z b) → b ∈ A :=
    fun t => Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩
  obtain ⟨a,m,first⟩ := Finset.exists_min_image A h ⟨i,mem p⟩
  have risk : AtRisk H S U (z a) := (Finset.mem_filter.mp m).2
  have next (v) (avoid : v = z a ∨ v ∉ U ∧ OpenAt H S U v) :
      ∃ j, z j ≠ v ∧ (z j ∉ U ∧ OpenAt H S U (z j)) ∧ Forward T h a j := by
    obtain ⟨w,y,e,n,d,o,k,r,t⟩ := risk.onward row apart entry single avoid
    obtain ⟨b,tb,rfl⟩ := unpin (up t)
    obtain ⟨j,l,c,rfl⟩ := g.boundary_gate dual low ind pins sides sub single gone risk e k d
      (fun hw => quiet w hw o)
    exact ⟨j,n,⟨d,o⟩,l,b,tb,fun s => r (congrArg z s),first _ (mem t),c⟩
  obtain ⟨j,_,d,u⟩ := next (z a) (.inl rfl)
  obtain ⟨k,n,_,v⟩ := next (z j) (.inr d)
  exact n (congrArg z (rank a (g.pinned.mp risk.1.2) k j v u))

end Flood

end
end FourColor.Augment.Local.Port.Height
