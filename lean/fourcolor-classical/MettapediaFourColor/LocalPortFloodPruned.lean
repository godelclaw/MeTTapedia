import MettapediaFourColor.LocalPortFloodPeel

/-!
# Eliminate a boundary conflict from a free side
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

/-- Around a deleted patch there is one exceptional boundary site.
The unrestricted vertices beyond its two flanks need no degree bound. -/
structure OneException (H : SimpleGraph W) [H.LocallyFinite] (K : Set W)
    (z : Fin k → W) (T : Fin k → Prop) (o : Fin k) : Prop where
  surf : Surface H
  net : Linked H K
  ring : Band H K z
  ind : ∀ i j, H.Adj (z i) (z j) → Near i j
  edge : EdgeOnly k
  outer : OutsideEdge H K z
  small : ∀ i, i ≠ o → H.degree (z i) ≤ 6
  low : ∀ i, ¬Near i o → ∀ w, H.Adj (z i) w → H.degree w ≤ 6
  contact : ∀ i, T i → Double H K (z i)
  inside : ∀ i, ∃ t ∈ K, H.Adj (z i) t
  start : ReleaseExcept H K z T o
  sparse : Sparse H z T

structure Pruned (H : SimpleGraph W) [Fintype W] [H.LocallyFinite] (K : Set W)
    (z : Fin k → W) (T : Fin k → Prop) (o : Fin k) (U : Finset W)
    : Prop extends OneException H K z T o where
  sub : U ⊆ Ports K
  hard : Stalled H (Support K z T) U

theorem Pruned.gone (f : Pruned H K z T o U) (c : ¬T i) (n : i ≠ o) : z i ∉ U :=
  f.ring.peel f.start f.small f.inside f.sub f.hard c n

theorem Pruned.left (f : Pruned H K z T o U)
    (risk : AtRisk H (Support K z T) U (z a))
    (quiet : ∀ b, Near b i → AtRisk H (Support K z T) U (z b) → b = a)
    (flank : Near a i) (other : Near a j) (ne : i ≠ j)
    (small : a ≠ o) (off : ¬T i) (reg : i ≠ o) (far : ¬Near i o) :
    OneOther H U (z a) (z j) := by
  have g := f.gone off reg
  refine f.ring.spend (T := T) f.sub f.outer (f.small _ small)
    (f.contact _ (f.ring.pinned.mp risk.1.2))
    flank other ne g ?_ ?_
  · obtain ⟨t,m,e⟩ := f.inside i
    apply f.hard.free_flank f.surf.around (f.low i far)
      ⟨g,t,fun q => port_iff.mp (f.sub q) m,e⟩ risk.1
    intro w adj u
    obtain ⟨b,_,rfl⟩ := unpin (show Pin (Support K z T) (Ports K) w from ⟨f.sub u.1.1,u.1.2⟩)
    exact congrArg z (quiet b (f.ind _ _ adj.symm) u)
  rintro t u v ⟨q,rfl⟩
  exact f.edge _ _ _ flank (f.ind _ _ u) (f.ind _ _ v)

end Flood

end
end FourColor.Augment.Local.Port.Height
