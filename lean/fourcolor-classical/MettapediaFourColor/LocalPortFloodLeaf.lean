import MettapediaFourColor.LocalPortFloodPruned

/-!
# Each exposed end of a path of surviving marks must face the exception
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


variable [Fintype W] [H.LocallyFinite]

theorem Pruned.leaf (f : Pruned H K z T o U)
    (risk : AtRisk H (Support K z T) U (z a))
    (quiet : ∀ b, Near b i → AtRisk H (Support K z T) U (z b) → b = a)
    (flank : Near a i) (other : Near a j) (ne : i ≠ j)
    (free : ¬T o) (reg : i ≠ o) (far : ¬Near i o) :
    j = o ∧ OneOther H U (z a) (z o) := by
  have mark := f.ring.pinned.mp risk.1.2
  have off : ¬T i := fun t => f.sparse a mark i t (f.ring.edge flank)
  have no : ¬T j := fun t => f.sparse a mark j t (f.ring.edge other)
  have n : a ≠ o := fun e => free (e ▸ mark)
  have one := f.left risk quiet flank other ne n off reg far
  by_cases hit : j = o
  · exact ⟨hit,hit ▸ one⟩
  have clear : ¬Near a o := by
    intro e
    exact (e.pair flank other ne).elim (Ne.symm reg) (Ne.symm hit)
  exact (f.hard.live_pair f.surf.twice (f.low _ clear) risk.2 one (f.gone no hit)).elim

theorem OneException.restore (f : OneException H K z T o)
    (field : FieldOn H (Ports K)) (x y : Fin k)
    (pair : ∀ U, Pruned H K z T o U → ∀ i, AtRisk H (Support K z T) U (z i) →
      (i = x ∨ i = y) ∧ OneOther H U (z i) (z o)) :
    ∃ p, Holds H (Support K z T) (Ports K) p := by
  by_contra no
  obtain ⟨U,sub,hard,bad⟩ := retained f.surf.planar (extend_link f.net f.inside T) no
  have apart : Apart H (Support K z T) U :=
    fun _ _ h l => f.sparse.apart ⟨sub h.1,h.2⟩ ⟨sub l.1,l.2⟩
  apply bad
  apply field.arms sub apart (z x) (z y) (z o)
  intro w h
  obtain ⟨b,_,rfl⟩ := unpin (show Pin (Support K z T) (Ports K) w from ⟨sub h.1.1,h.1.2⟩)
  obtain ⟨u,v⟩ := pair U ⟨f,sub,hard⟩ b h
  exact ⟨u.imp (congrArg z) (congrArg z),v⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
