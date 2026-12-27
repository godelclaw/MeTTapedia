import MettapediaFourColor.LocalPortFloodSpend

/-!
# Peel all unmarked sites except a designated position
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
  {a b i j o : Fin k} {r s t v w : W} {U Y : Finset W} {S : Set W}


/-- A free site can be deleted by losing two neighbours, or by
losing one and seeing two others that must share a colour. -/
def ReleaseExcept (H : SimpleGraph W) (K : Set W) (z : Fin k → W) (T : Fin k → Prop)
    (o : Fin k) :=
  ∀ i, ¬T i → i ≠ o → Double H K (z i) ∨
    (∃ j, Near i j ∧ ¬T j ∧ j ≠ o ∧ Double H K (z j)) ∨
    (∃ a b, a ≠ b ∧ T a ∧ T b ∧ Near i a ∧ Near i b)

variable [Fintype W] [H.LocallyFinite]

theorem Band.peel (g : Band H K z) (start : ReleaseExcept H K z T o)
    (low : ∀ i, i ≠ o → H.degree (z i) ≤ 6)
    (inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t)
    (sub : U ⊆ Ports K) (hard : Stalled H (Support K z T) U)
    (c : ¬T i) (n : i ≠ o) : z i ∉ U := by
  have gone {t} (m : t ∈ K) : t ∉ U := fun e => port_iff.mp (sub e) m
  have early {j} (f : ¬T j) (d : j ≠ o) (pair : Double H K (z j)) : z j ∉ U := by
    intro m
    obtain ⟨p,h,q,l,b,x,y⟩ := pair
    exact hard _ m (mt g.pinned.mp f) (two (low _ d) (gone h) x.symm b y.symm (.inl (gone l)))
  intro m
  obtain ⟨u,r,e⟩ := inside i
  have step (t : W) := two (a := t) (S := Support K z T) (low _ n) (gone r) e
  have dist (j) : z j ≠ u := fun h => g.outer j (h.symm ▸ r)
  apply hard _ m (mt g.pinned.mp c)
  rcases start i c n with p|⟨j,f,l,d,b⟩|⟨a,b,t,h,l,f,q⟩
  · exact (early c n p m).elim
  · exact step _ (dist _) (g.edge f) (.inl (early l d b))
  exact step _ (dist _) (g.edge f) (.inr
    ⟨g.pinned.mpr h,_,g.pinned.mpr l,g.edge q,dist _,g.inj.ne (Ne.symm t)⟩)

end Flood

end
end FourColor.Augment.Local.Port.Height
