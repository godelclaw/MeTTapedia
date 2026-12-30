import MettapediaFourColor.LocalPortDuplexBends

/-!
# Following one physical separator through a named six-ring word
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

theorem nz (ne : a ≠ b) : a+b ≠ 0 :=
  (show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by decide) _ _ ne

theorem Line.bit_eq (h : Line p q e) (i : W) : bit e (p i) = bit e (q i) := by
  rcases h i with u|u
  · rw [u]
  rw [← u]
  exact (show ∀ x y : Ink, bit y x = bit y (x+y) by decide +kernel) _ _

theorem Line.same (h : Line p q e) {f : W → F2} (g : Flat H p e f) : Flat H q e f := by
  intro i j ij e
  apply g ij
  rw [h.bit_eq,h.bit_eq]
  exact e

theorem track (p : W → Ink) (e : Ink) (f : W → F2) : Line p (paint p e f) e := by
  intro i
  by_cases a : f i = 0 <;> simp [paint,a]

def colour (w : Word 6) (e : Ink) (j : Fin 6) :=
  if j < 3 then bit e (w 3) else bit e (w 4)

def shore (w : Word 6) (e : Ink) (j : Fin 6) : Word 6 :=
  fun i => if between 3 j i ∧ bit e (w i) = colour w e j then w i + e else w i

/-- Stay on one side of the separating cut and on one value of the
unchanged bit. Both inactive vertices retain their original labels. -/
theorem move [Finite W] (v : PairPatch G x y z) (cl : Moment.Closed (away2 G x y) S)
    (hp : p ∈ fibre S x y z w t t) (u : e ≠ 0) (k : Turn w e 3) :
    ∃ j, j ≠ 3 ∧ Turn w e j ∧
      ∃ r ∈ fibre S x y z (shore w e j) t t, Line p r e := by
  obtain ⟨h,i,l,rfl⟩ := at_fibre.mp hp
  obtain ⟨j,ne,yj,b,hb,m⟩ := v.divides p e 3 k
  let c := colour (p ∘ z) e j
  let f : W → F2 := fun w => if w ≠ x ∧ w ≠ y ∧ bit e (p w) = c then b w else 0
  have g : Flat (away2 G x y) p e f := by
    intro w t adj s
    have nw : w ≠ x := adj.1
    have nt : t ≠ x := adj.2.1
    have nw' : w ≠ y := adj.2.2.1
    have nt' : t ≠ y := adj.2.2.2.1
    simp [f,nw,nt,nw',nt',s,hb adj s]
  have r := Binary.Restore.along cl h ((g.run (cl.good p h) u).route u)
  refine ⟨j,ne,yj,_,at_fibre.mpr ⟨r,?_,?_,?_⟩,track _ _ _⟩
  · simp [paint,f,i]
  · simp [paint,f,l]
  funext z'
  have r := m z'
  by_cases a : bit e (p (z z')) = colour (p ∘ z) e j <;>
    by_cases t : b (z z') = 0 <;>
    simp [paint,f,shore,(v.free z').1,(v.free z').2,a,← r,t,c]

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
