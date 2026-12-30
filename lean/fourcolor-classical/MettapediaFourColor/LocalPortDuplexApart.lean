import MettapediaFourColor.LocalPortDuplexTranslate

/-!
# Two exits cannot reach the same bit assignment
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

open PlanarCuts
def secondWord (a b c d : Ink) : Word 6 := ![b,a,c,d,b,c]

theorem cut [Finite W] (cl : Moment.Closed H S) (hp : p ∈ S) (hq : q ∈ S)
    (k : Line p q e) (u : e ≠ 0) (t : F2) :
    (fun i => if bit e (p i) = t then q i else p i) ∈ S := by
  let f : W → F2 := fun i => if bit e (p i) = t then mask p q i else 0
  have g : Flat H p e f := by
    intro i j ij e
    unfold f
    rw [e,mask_read k (cl.good _ hp) (cl.good _ hq) u ij e]
  have r := Binary.Restore.along cl hp ((g.run (cl.good _ hp) u).route u)
  have f' : paint p e f = (fun i => if bit e (p i) = t then q i else p i) := by
    funext j
    by_cases h : bit e (p j) = t
    · by_cases s : p j = q j
      · simp [paint,f,mask,s]
      simp [paint,f,mask,h,s,(k j).resolve_left s]
    simp [paint,f,h]
  rwa [f'] at r

variable [Fintype W] [G.LocallyFinite] {R : Data G}

theorem apart (l : Block G R x y z S) (m : Names a b c d)
    (hp : p ∈ fibre S x y z (sideWord a b c d) t t)
    (hq : q ∈ fibre S x y z (secondWord a b c d) t t) : ¬ Line p q (a + b) := by
  intro k
  obtain ⟨f,_,_,first⟩ := at_fibre.mp hp
  obtain ⟨g,_,_,last⟩ := at_fibre.mp hq
  have u := cut l.cl f g k (nz m.ab) (bit (a+b) a)
  have j := match_bit a b
  have t : bit (a+b) d = bit (a+b) c := by rw [twin m,match_bit]
  have n := (separate_bit m).symm
  apply forbidden l m.bacd.abdc u
  funext i
  change (if bit (a+b) ((p ∘ z) i) = bit (a+b) a then (q ∘ z) i else (p ∘ z) i) = _
  rw [first,last]
  fin_cases i <;> simp [sideWord,secondWord,j,t,n]

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
