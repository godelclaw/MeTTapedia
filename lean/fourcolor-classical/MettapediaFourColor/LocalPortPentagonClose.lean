import MettapediaFourColor.LocalPortPentagonWalk

/-!
# Closing the sides of a pentagon inside a given class

Adjoin just the edges of the indicated five-cycle on the existing
vertex set. No other vertices are identified or removed. Every
exchange has precisely the same action on this augmented graph.
This is a statement about one starting class. It makes no assumption
about the other classes of the augmented graph.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}

namespace PlanarCuts


namespace Pentagon

def close (H : SimpleGraph W) (t : Fin 5 → W) : SimpleGraph W where
  Adj x y := H.Adj x y ∨
    (x ≠ y ∧ ∃ i j : Fin 5, t i = x ∧ t j = y ∧ (j = i+1 ∨ i = j+1))
  symm := by
    constructor
    rintro u v (e|⟨ne,i,j,rfl,rfl,adj⟩)
    · exact .inl e.symm
    exact .inr ⟨ne.symm,j,i,rfl,rfl,adj.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) (fun u => u.1 rfl)⟩

omit [NeZero k] in
theorem sub (t : Fin 5 → W) : H ≤ close H t := fun _ _ h => .inl h

variable {s : Fin 5 → Fin k} (b : Pentagon H p z s)
include b

theorem upper : close H (z ∘ s) ≤ Vertex.forced H p := by
  rintro x y (e|⟨_,i,j,rfl,rfl,adj⟩)
  · exact Vertex.le_forced b.ok e
  exact (b.induced i j).mpr adj

theorem ring (i j : Fin 5) : (close H (z ∘ s)).Adj (z (s i)) (z (s j)) ↔
    j = i+1 ∨ i = j+1 := by
  refine ⟨fun h => (b.induced i j).mp (b.upper h),fun h => ?_⟩
  exact .inr ⟨((b.induced _ _).mpr h).ne,i,j,rfl,rfl,h⟩

theorem flip (path : Vertex.Route H p q) (a : Ink) (r : W) :
    Vertex.flip (close H (z ∘ s)) q a r = Vertex.flip H q a r :=
  Vertex.same_flip (sub _) b.upper path a r

theorem exact_class :
    Vertex.Proper (close H (z ∘ s)) p ∧ Vertex.Route (close H (z ∘ s)) p = Vertex.Route H p :=
  (Vertex.maximal (sub _)).mp b.upper

theorem no_extension (path : Vertex.Route (close H (z ∘ s)) p q) (a : Ink) :
    ∃ i, q (z (s i)) = a :=
  b.full q (b.exact_class.2 ▸ path) a

end Pentagon
end PlanarCuts

end
end FourColor.Augment.Local.Port.Dual
