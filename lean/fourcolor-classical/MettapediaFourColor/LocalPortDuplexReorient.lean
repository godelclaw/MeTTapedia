import MettapediaFourColor.LocalPortDuplexArrive
import MettapediaFourColor.LocalPortDuplexApart

/-!
# Parallel pairs from opposite orientations of a shared disk
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

theorem together (k : Line p q e) (x y : W) (t : Ink) :
    Line (rename x y (1,t,t) p) (rename x y (1,t,t) q) e := by
  intro i
  by_cases a : i = x
  · subst i
    by_cases b : x = y <;> simp [rename,Tally.change,b]
  by_cases b : i = y
  · subst i
    simp [rename,Tally.change]
  simpa [rename,Tally.change,a,b] using k i

variable [Fintype W] [G.LocallyFinite] {R : Data G}

variable (l : Block G R x y z S)
include l

theorem side (m : Names a b c d) (t : Ink) :
    Reaches (fibre S x y z (sideWord a b c d) t t) (fibre S x y z (goal a b c d) t t)
      (a + b) := by
  obtain ⟨p,hp,q,hq,r,hr,k,i,j⟩ := side_exit l m
  have g : ∀ {w : Word 6} {p}, p ∈ fibre S x y z w d d →
      rename x y (1,t,t) p ∈ fibre S x y z w t t := by
    intro w p h
    exact send l.patch l.cl h (1,t,t)
  have f := at_fibre.mp hq
  have h := at_fibre.mp hr
  exact ⟨_,g hp,_,g hq,_,g hr,fun e => k (rename_inj x y (1,t,t)
    (f.2.1.trans h.2.1.symm) (f.2.2.1.trans h.2.2.1.symm) e),together i _ _ _,together j _ _ _⟩

omit l [Fintype W] [G.LocallyFinite] in
theorem unswap {w' : Word 6} (v : w ∘ (fun i => 3 - i) = w')
    (h : p ∈ fibre S x y (mirror z) w t t) : p ∈ fibre S x y z w' t t := by
  obtain ⟨e,j,k,f⟩ := at_fibre.mp h
  refine at_fibre.mpr ⟨e,j,k,?_⟩
  rw [← v,← f]
  funext i
  simp [mirror]

theorem other (m : Names a b c d) (t : Ink) :
    Reaches (fibre S x y z (secondWord a b c d) t t) (fibre S x y z (goal a b c d) t t)
      (a + b) := by
  have v : sideWord d c b a ∘ (fun i => 3 - i) = secondWord a b c d := by
    funext j
    fin_cases j <;> rfl
  have f : goal d c b a ∘ (fun i => 3 - i) = goal a b c d := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨_,hp,_,hq,_,hr,k,i,j⟩ := side l.mirror m.cdab.bacd.abdc t
  rw [twin m,add_comm]
  exact ⟨_,unswap v hp,_,unswap f hq,_,unswap f hr,k,i,j⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
