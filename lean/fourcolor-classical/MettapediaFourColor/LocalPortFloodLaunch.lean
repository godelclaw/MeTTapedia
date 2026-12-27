import MettapediaFourColor.LocalPortFloodOrder

/-!
# Free the first two layers by deleting neighbours or sharing a name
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
  {a b i : Fin k} {r s v : W}


def Double (H : SimpleGraph W) (K : Set W) (v : W) :=
  ∃ r ∈ K, ∃ s ∈ K, s ≠ r ∧ H.Adj r v ∧ H.Adj s v

def Release (H : SimpleGraph W) (K : Set W) (z : Fin k → W) (T : Fin k → Prop) :=
  ∀ i, ¬T i → Double H K (z i) ∨
    (∃ j, Near i j ∧ ¬T j ∧ Double H K (z j)) ∨
    (∃ a b, a ≠ b ∧ T a ∧ T b ∧ Near i a ∧ Near i b)

variable [Fintype W] [H.LocallyFinite]

theorem Band.launch_rim (g : Band H K z) (start : Release H K z T)
    (low : ∀ i, ¬T i → H.degree (z i) ≤ 6) :
    Exposed H (Support K z T) (Ports K) := by
  intro U sub hard
  have gone {t} (m : t ∈ K) : t ∉ U := fun e => port_iff.mp (sub e) m
  have early {j} (c : ¬T j) (d : Double H K (z j)) : z j ∉ U := by
    intro m
    obtain ⟨p,h,q,l,n,e,f⟩ := d
    have off := mt g.pinned.mp c
    exact hard _ m off (two (low _ c) (gone h) e.symm n f.symm (.inl (gone l)))
  intro u d
  have r : u ∈ K := Classical.byContradiction (fun o => d (port_iff.mpr o))
  rintro ⟨v,e,m,off⟩
  obtain ⟨i,rfl⟩ := g.covers r e (port_iff.mp (sub m))
  have c := mt g.pinned.mpr off
  have step (t : W) := two (a := t) (S := Support K z T) (low _ c) (gone r) e.symm
  have dist (j) : z j ≠ u := fun h => g.outer j (h.symm ▸ r)
  rcases start i c with p|⟨j,f,n,l⟩|⟨a,b,t,h,l,f,q⟩
  · exact early c p m
  · exact hard _ m off (step _ (dist _) (g.edge f) (.inl (early n l)))
  exact hard _ m off (step _ (dist _) (g.edge f) (.inr
    ⟨g.pinned.mpr h,_,g.pinned.mpr l,g.edge q,dist _,g.inj.ne (Ne.symm t)⟩))

theorem Band.launch (g : Band H K z) (start : Release H K z T)
    (low : ∀ i ∈ Ports K, i ∉ Support K z T → H.degree i ≤ 6) :
    Exposed H (Support K z T) (Ports K) :=
  g.launch_rim start fun i f => low _ (port_iff.mpr (g.outer i)) (mt g.pinned.mp f)

end Flood

end
end FourColor.Augment.Local.Port.Height
