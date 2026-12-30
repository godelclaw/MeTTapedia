import MettapediaFourColor.LocalPortBinaryRail

/-!
# The exact joint choices on all unordered pairs of sectors
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

namespace Tracks

variable {i j l r : W} {s : W → W → F2}

/-- Two edges join the same unordered pair of components of the fixed bit. -/
def Same (H : SimpleGraph W) (X : W → F2) (i j l r : W) :=
  let c := (graph H X).Reachable
  (c i l ∧ c j r) ∨ (c i r ∧ c j l)

theorem Same.refl (H : SimpleGraph W) (X : W → F2) (i j : W) : Same H X i j i j :=
  .inl ⟨.rfl,.rfl⟩

theorem Same.symm (e : Same H X i j l r) : Same H X l r i j :=
  e.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩) (fun h => .inr ⟨h.2.symm,h.1.symm⟩)

theorem Same.flip (e : Same H X i j l r) : Same H X i j r l :=
  e.elim .inr .inl

theorem Same.trans {x y : W} (e : Same H X i j l r) (f : Same H X l r x y) :
    Same H X i j x y := by
  rcases e with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases f with ⟨c,d⟩ | ⟨c,d⟩
  · exact .inl ⟨a.trans c,b.trans d⟩
  · exact .inr ⟨a.trans c,b.trans d⟩
  · exact .inr ⟨a.trans d,b.trans c⟩
  · exact .inl ⟨a.trans d,b.trans c⟩

theorem Same.read (f : Fits H X Y) (g : Fits H X Z) (e : Same H X i j l r) :
    (Y i + Y j) + (Z i + Z j) = (Y l + Y r) + (Z l + Z r) := by
  rw [add_add_add_comm (Y i),add_add_add_comm (Y l)]
  rcases e with ⟨a,b⟩ | ⟨a,b⟩
  · rw [f.same g a,f.same g b]
  rw [f.same g a,f.same g b,add_comm]

def Constant (H : SimpleGraph W) (X : W → F2) (s : W → W → F2) :=
  ∀ ⦃i j l r⦄, H.Adj i j → H.Adj l r → Same H X i j l r → s i j = s l r

/-- All combinations of the marks work, with no bound on their number. -/
theorem choose_iff (int : Contour.Integrates H) (f : Fits H X Y)
    (sym : ∀ i j, s i j = s j i) :
    (Constant H X s ∧ ∀ ⦃i j⦄, H.Adj i j → X i = X j → s i j = 0) ↔
      ∃ Z, Fits H X Z ∧ Realizes H s Y Z := by
  constructor
  · rintro ⟨c,off⟩
    refine (iff_realizable int f sym).mp ⟨sym,off,?_⟩
    intro i j l e b g u
    exact c e b (.inr ⟨(SimpleGraph.Adj.reachable (G := graph H X) ⟨g.symm,u⟩),.rfl⟩)
  intro h
  refine ⟨?_,((iff_realizable int f sym).mpr h).off⟩
  obtain ⟨Z,g,a⟩ := h
  intro i j l r e b same
  rw [a e,a b,same.read f g]

attribute [local instance] Classical.propDecidable

def pulse (H : SimpleGraph W) (X : W → F2) (i j l r : W) : F2 :=
  if Same H X i j l r then 1 else 0

theorem select (int : Contour.Integrates H) (f : Fits H X Y) (d : X i ≠ X j) :
    ∃ Z, Fits H X Z ∧ Realizes H (pulse H X i j) Y Z := by
  have swap (x y : W) : pulse H X i j x y = pulse H X i j y x := by
    have e : Same H X i j x y ↔ Same H X i j y x := ⟨Same.flip,Same.flip⟩
    simp only [pulse,e]
  refine (choose_iff int f swap).mp ⟨?_,?_⟩
  · intro l r x y _ _ a
    have e : Same H X i j l r ↔ Same H X i j x y :=
      ⟨fun h => h.trans a,fun h => h.trans a.symm⟩
    simp only [pulse,e]
  intro l r _ g
  apply ite_eq_right
  rintro (⟨a,b⟩ | ⟨a,b⟩)
  · exact d ((Chamber.Layer.mono a).trans (g.trans (Chamber.Layer.mono b).symm))
  exact d ((Chamber.Layer.mono a).trans (g.symm.trans (Chamber.Layer.mono b).symm))

end Tracks

end
end FourColor.Augment.Local.Port.Vertex.Binary
