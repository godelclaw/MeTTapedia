import MettapediaFourColor.LocalPortFloodAccess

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

theorem Band.tight (g : Band H K z) (dual : Twice H)
    (low : ∀ i, H.degree (z i) ≤ 6) (pins : ∀ i, T i → Double H K (z i))
    (sides : Flanks T) (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (V : Finset W) (sub : V ⊆ Ports K)
    (quiet : ∀ i, i ∉ Ports K → ¬OpenAt H (Support K z T) V i) :
    Tight H (Support K z T) (Ports K) V := by
  have erased (i) (off : ¬T i) : z i ∉ V := by
    obtain ⟨x,m,e⟩ := inside i
    exact fun r => quiet _ (mt port_iff.mp (not_not.mpr m)) ⟨_,e.symm,r,mt g.pinned.mp off⟩
  intro b pin openAt y m e dead
  obtain ⟨i,t,rfl⟩ := unpin pin
  obtain ⟨j,l,n,f,h,x,u⟩ := sides i t
  obtain ⟨a,_,rfl⟩ := g.rim_loss dual watch_loss (low i) openAt (pins i t)
    (fun _ s w => port_iff.mp (sub w) s) ⟨j,l,n,f,h,erased j x,erased l u⟩ e dead (port_iff.mp m)
  obtain ⟨v,q,r⟩ := inside a
  exact ⟨v,mt port_iff.mp (not_not.mpr q),r⟩

theorem Band.open_seam (g : Band H K z) (surf : Surface H)
    (low : ∀ i, H.degree (z i) ≤ 6) (clear : Access H (Support K z T) (Ports K))
    (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (net : Linked H K) (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (pair : ∀ i ∈ K, ∃ j ∈ K, H.Adj i j)
    (sep : Sparse H z T) (start : Release H K z T)
    {R : Fin k → Prop} (active : ∀ i, T i → 6 ≤ H.degree (z i) → R i)
    {h : Fin k → ℕ} (rank : Order R h) :
    ∃ p, Holds H (Support K z T) (Ports K) p := by
  let S := Support K z T
  have apart : Apart H S (Ports K) := sep.apart
  by_contra no
  have back (i) (m : i ∉ Ports K) : ∃ j, j ∉ Ports K ∧ H.Adj i j := by
    obtain ⟨j,n,e⟩ := pair i (not_not.mp (mt port_iff.mpr m))
    exact ⟨j,mt port_iff.mp (not_not.mpr n),e⟩
  obtain ⟨U,sub,live,single,q⟩ := access_core surf (extend_link net inside T) apart
    back (g.launch_rim start (fun i _ => low i)) clear (g.tight surf.twice low pins sides inside) no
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
  obtain ⟨x,m,_⟩ := inside 0
  exact g.seam_clear surf.around surf.twice (fun i _ => low i) ind pins sides sub single gone
    safe entry quiet active rank
    (first_risk surf.connected surf.around surf.twice safe single (seed x m) live)

theorem Band.seam_start (g : Band H K z) (surf : Surface H)
    (low : ∀ i, H.degree i ≤ 6) (ind : ∀ i j, H.Adj (z i) (z j) → Near i j)
    (pins : ∀ i, T i → Double H K (z i)) (sides : Flanks T)
    (net : Linked H K) (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (pair : ∀ i ∈ K, ∃ j ∈ K, H.Adj i j)
    (sep : Sparse H z T) (start : Release H K z T)
    {h : Fin k → ℕ} (rank : Order T h) :
    ∃ p, Holds H (Support K z T) (Ports K) p :=
  g.open_seam surf (fun _ => low _) (.inl (clear_low fun _ _ _ => low _)) ind pins sides
    net inside pair sep start (fun _ m _ => m) rank

end Flood

end
end FourColor.Augment.Local.Port.Height
