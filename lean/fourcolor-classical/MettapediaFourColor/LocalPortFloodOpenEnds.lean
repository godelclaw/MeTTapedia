import MettapediaFourColor.LocalPortFloodBlockedEnds

/-!
# Opening a wheel when two separate ends are impossible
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

theorem Band.open_ends_of_cold (g : Band H K z) (surf : Surface H)
    (low : ∀ i, ¬T i → H.degree (z i) ≤ 6) (field : FieldOn H (Ports K))
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → ¬Hot H z i → Double H K (z i)) (sides : Flanks T)
    (net : Linked H K) (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (pair : ∀ i ∈ K, ∃ j ∈ K, H.Adj i j)
    (sep : Sparse H z T) (start : Release H K z T)
    {h : Fin k → ℕ} (rank : Order T h) (clear : ¬BlockedEnds H z T) :
    ∃ p, Holds H (Support K z T) (Ports K) p := by
  let S := Support K z T
  have apart : Apart H S (Ports K) := sep.apart
  by_contra no
  obtain ⟨U,sub,hard,bad⟩ := retained surf.planar (extend_link net inside T) no
  have q := g.launch_rim start low U sub hard
  have up {i} (m : Pin S U i) : Pin S (Ports K) i := ⟨sub m.1,m.2⟩
  have safe : Apart H S U := fun _ _ i j => apart (up i) (up j)
  have quiet (i) (m : i ∈ K) : ¬OpenAt H S U i :=
    q i (mt port_iff.mp (not_not.mpr m))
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
  exact clear (g.two_ends_of_cold surf.around surf.twice ind pins sides sub hard gone sep
    safe entry quiet field bad rank)

theorem Band.open_ends (g : Band H K z) (surf : Surface H)
    (low : ∀ i, ¬T i → H.degree (z i) ≤ 6) (field : FieldOn H (Ports K))
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (net : Linked H K) (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (pair : ∀ i ∈ K, ∃ j ∈ K, H.Adj i j)
    (sep : Sparse H z T) (start : Release H K z T)
    {h : Fin k → ℕ} (rank : Order T h) (clear : ¬BlockedEnds H z T) :
    ∃ p, Holds H (Support K z T) (Ports K) p :=
  g.open_ends_of_cold surf low field ind (fun i a _ => pins i a) sides net inside pair
    sep start rank clear

end Flood

end
end FourColor.Augment.Local.Port.Height
