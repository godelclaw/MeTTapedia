import MettapediaFourColor.LocalPortCubePlane

/-!
# Lifting the four discrepancies into eight independent switches
-/
namespace FourColor.Augment.Local.Port.Vertex.Cube
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}

theorem free_of_marks (ok : Vertex.Proper H p) (finish : Vertex.Proper H q)
    {b : W → F2} (m : Marks H p q (ink 3) b) : Independent H p q := by
  let f := fun i => lift (diff p q i) (b i)
  have last : view p f top = q := by
    funext i
    exact (show ∀ x y : Ink, ∀ b : F2, x + act (lift (x+y) b) top = y by
      decide +kernel) (p i) (q i) (b i)
  refine ⟨f,last,?_⟩
  intro s i j ij
  have yes : name p i j + act (f i + f j) top ≠ 0 := by
    rw [← edge,last]
    exact regular.mpr (finish ij)
  have mask := m ij
  have law : f i + f j = unit (act (f i + f j) top) :=
    (show ∀ u v : Ink, ∀ x y : F2, x+y = pulse (ink 3) u v →
      lift u x + lift v y = unit (act (lift u x + lift v y) top) by
        decide +kernel) _ _ _ _ mask
  apply regular.mp
  rw [edge]
  exact cube_corner.mpr ⟨regular.mpr (ok ij),yes,law⟩ s

/-- On any graph a single direction suffices. For a fixed pair of
endpoints, the only lift ambiguity is one global bit per component. -/
theorem classified (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) :
    Independent H p q ↔ ∃ b, Marks H p q (ink 3) b :=
  ⟨fun h => potentials h (by decide +kernel),fun ⟨_,m⟩ => free_of_marks ok finish m⟩

theorem no_turn_of_marks {a : Ink} (nz : a ≠ 0)
    {b : W → F2} (m : Marks H p q a b) : ¬ Turns H p q := by
  rintro ⟨i,j,k,x,y,t,u,v,w⟩
  have zero : flag p q a i j + flag p q a j k + flag p q a k i = 0 := by
    rw [← m x,← m y,← m t]
    exact (show ∀ i j k : F2, (i+j)+(j+k)+(k+i)=0 by decide +kernel) _ _ _
  have check : ∀ a i j k : Ink, a ≠ 0 → i ≠ j → j ≠ k → k ≠ i →
      pulse a i j + pulse a j k + pulse a k i ≠ 0 := by decide +kernel
  exact check a (diff p q i) (diff p q j) (diff p q k) nz (mt diff_eq.mp u)
    (mt diff_eq.mp v) (mt diff_eq.mp w) zero

theorem no_turn (ind : Independent H p q) : ¬ Turns H p q := by
  have nz : ink 3 ≠ 0 := by decide +kernel
  obtain ⟨b,h⟩ := potentials ind nz
  exact no_turn_of_marks nz h

theorem independent_iff (disk : Contour.Integrates H)
    (ok : Vertex.Proper H p) (finish : Vertex.Proper H q) :
    Independent H p q ↔ ¬ Turns H p q :=
  ⟨no_turn, fun h => (classified ok finish).mpr (marked disk h (by decide +kernel))⟩

end
end FourColor.Augment.Local.Port.Vertex.Cube
