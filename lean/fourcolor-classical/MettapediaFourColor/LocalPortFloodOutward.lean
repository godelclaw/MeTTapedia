import MettapediaFourColor.LocalPortFloodLeaf

/-!
# Peel the marked paths towards a single exceptional site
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


/-- Each mark has an outward flank. Any further mark across this
flank comes earlier in the order and is clear of the exceptional site. -/
def Outward (T : Fin k → Prop) (o : Fin k) (order : Fin k → ℕ) :=
  ∀ a, T a → ∃ i j, Near a i ∧ Near a j ∧ i ≠ j ∧ i ≠ o ∧ ¬Near i o ∧
    ∀ b, T b → Near b i → b ≠ a → ¬Near b o ∧ order b < order a

variable [Fintype W] [H.LocallyFinite] {order : Fin k → ℕ}

theorem Pruned.towards (f : Pruned H K z T o U) (free : ¬T o)
    (pick : Outward T o order) (a : Fin k) (risk : AtRisk H (Support K z T) U (z a)) :
    Near a o ∧ OneOther H U (z a) (z o) := by
  induction a using (measure order).wf.induction with
  | h a ih =>
    obtain ⟨i,j,l,r,n,g,c,step⟩ := pick a (f.ring.pinned.mp risk.1.2)
    have quiet : ∀ b, Near b i → AtRisk H (Support K z T) U (z b) → b = a := by
      intro b e h
      by_contra v
      obtain ⟨off,lt⟩ := step b (f.ring.pinned.mp h.1.2) e v
      exact off (ih b lt h).1
    obtain ⟨eq,one⟩ := f.leaf risk quiet l r n free g c
    exact ⟨eq ▸ r,one⟩

theorem OneException.outward (f : OneException H K z T o)
    (field : FieldOn H (Ports K)) (free : ¬T o) (pick : Outward T o order)
    (l : Near o a) (r : Near o b) (ne : a ≠ b) :
    ∃ p, Holds H (Support K z T) (Ports K) p := by
  apply f.restore field a b
  intro U g i e
  obtain ⟨u,v⟩ := g.towards free pick i e
  exact ⟨u.flip.pair l r ne,v⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
