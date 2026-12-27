import MettapediaFourColor.LocalPortFloodBand

/-!
# Short cycles locate all possible connections between anchors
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


def Square (H : SimpleGraph W) := ∀ ⦃r a v b⦄, H.Adj r a → H.Adj a v →
  H.Adj v b → H.Adj b r → r ≠ v → a ≠ b → H.Adj r v ∨ H.Adj a b

def Across (H : SimpleGraph W) := ∀ ⦃r s a b v⦄,
  H.Adj r a → H.Adj r s → H.Adj s b → H.Adj a v → H.Adj b v →
  r ≠ v → s ≠ v → a ≠ b → ¬H.Adj a b → ¬H.Adj r b → ¬H.Adj s a →
  ∃ t, H.Adj r t ∧ H.Adj s t ∧ H.Adj a t ∧ H.Adj b t

/-- Two anchors touch a common interior vertex, or touch consecutive
interior vertices and have no two-step path along the perimeter. -/
def Close (H : SimpleGraph W) (K : Set W) (z : Fin k → W) (a b : Fin k) :=
  (∃ r ∈ K, H.Adj r (z a) ∧ H.Adj r (z b)) ∨
    (¬Arc a b ∧ ∃ r ∈ K, ∃ s ∈ K, H.Adj r (z a) ∧ H.Adj r s ∧ H.Adj s (z b))

theorem Band.shortcut (g : Band H K z) (sq : Square H) (ac : Across H)
    (diff : a ≠ b) (sep : ¬ H.Adj (z a) (z b)) (near : Close H K z a b)
    (off : v ∉ K) (l : H.Adj (z a) v) (e : H.Adj (z b) v) :
    ∃ i, Near a i ∧ Near b i ∧ z i = v := by
  by_cases meet : ∃ t ∈ K, H.Adj t (z a) ∧ H.Adj t (z b)
  · obtain ⟨t,m,u,w⟩ := meet
    have d := (sq u l e.symm w.symm (fun h => off (h ▸ m)) (g.inj.ne diff)).resolve_right sep
    obtain ⟨i,rfl⟩ := g.covers m d off
    exact ⟨i,g.short m u d l,g.short m w d e,rfl⟩
  obtain ⟨long,r,m,s,n,u,f,w⟩ := near.resolve_left meet
  obtain ⟨t,p,q,h,j⟩ := ac u f w l e (fun b => off (b ▸ m))
    (fun b => off (b ▸ n)) (g.inj.ne diff) sep
    (fun y => meet ⟨_,m,u,y⟩) (fun y => meet ⟨_,n,y,w⟩)
  have ex : t ∉ K := fun y => meet ⟨_,y,h.symm,j.symm⟩
  obtain ⟨i,rfl⟩ := g.covers m p ex
  exact (long ⟨i,g.short m u p h,g.short n w q j⟩).elim

end Flood

end
end FourColor.Augment.Local.Port.Height
