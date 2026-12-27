import MettapediaFourColor.LocalPortFloodSeamClear

/-!
# A single exterior colouring from the order on the rim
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

theorem Band.seam_start (g : Band H K z) (surf : Surface H)
    (low : ∀ i, H.degree i ≤ 6) (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (net : Linked H K) (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (pair : ∀ i ∈ K, ∃ j ∈ K, H.Adj i j)
    (sep : Sparse H z T) (start : Release H K z T)
    {h : Fin k → ℕ} (rank : Order T h) :
    ∃ p, Holds H (Support K z T) (Ports K) p := by
  let S := Support K z T
  have bound : ∀ i ∈ Ports K, i ∉ S → H.degree i ≤ 6 := fun i _ _ => low i
  have apart : Apart H S (Ports K) := sep.apart
  by_contra no
  obtain ⟨U,sub,_,live,hard⟩ := core surf.planar (extend_link net inside T)
    (fun _ m _ n l r => apart ⟨m,l⟩ ⟨n,r⟩) no
  have up {i} (m : Pin S U i) : Pin S (Ports K) i := ⟨sub m.1,m.2⟩
  have safe : Apart H S U := fun _ _ i j => apart (up i) (up j)
  have single := single_loss bound sub hard
  have quiet (i) (m : i ∈ K) : ¬OpenAt H S U i :=
    g.launch start bound U sub hard i (mt port_iff.mp (not_not.mpr m))
  have deleted (i) (m : i ∈ K) : i ∉ U := fun v => port_iff.mp (sub v) m
  have gone (i) (n : ¬T i) : z i ∉ U := by
    obtain ⟨t,m,e⟩ := inside i
    exact fun w => quiet t m ⟨_,e.symm,w,mt g.pinned.mp n⟩
  have seed (i) (m : i ∈ K) : Reach H U i := by
    obtain ⟨j,n,e⟩ := pair i m
    exact ⟨deleted i m,j,deleted j n,e⟩
  have entry : Entry H S U := by
    intro a p
    obtain ⟨i,_,rfl⟩ := unpin (up p)
    obtain ⟨t,m,e⟩ := inside i
    exact ⟨t,e,seed t m,quiet t m⟩
  obtain ⟨x,m,_⟩ := inside 0
  exact g.seam_clear surf.around surf.twice low ind pins sides sub single gone safe entry quiet
    rank (first_risk surf.connected surf.around surf.twice safe single (seed x m) live)

end Flood

end
end FourColor.Augment.Local.Port.Height
