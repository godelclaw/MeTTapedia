import MettapediaFourColor.LocalPortBinaryChannels

/-!
# An open switch has exactly two rim gaps. A closed switch repeats a field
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

variable {k : ℕ} [NeZero k] {z : Fin k → W} {l r : Fin k} {i j : W}

/-- The two gaps come from the same unordered pair of sectors. No
third occurrence of the pair on this walk is possible. -/
theorem ends (d : Divides H z) (h : Trail.Sides H z X l r) (a : Fin k) :
    Same H X (z l) (z (l + 1)) (z a) (z (a + 1)) ↔ a = l ∨ a = r := by
  constructor
  · rintro (⟨b,c⟩ | ⟨b,c⟩)
    · apply Or.inl
      have u : Trail.Sides H z X r a :=
        ⟨h.symm.1,h.2.2.symm.trans c,h.2.1.symm.trans b⟩
      exact u.unique d h.symm
    exact .inr ((show Trail.Sides H z X l a from ⟨h.1,b,c⟩).unique d h)
  rintro (rfl | rfl)
  · exact Same.refl _ _ _ _
  exact .inr h.2

theorem single_pair (d : PlanarCuts H z) (int : Contour.Integrates H)
    (f : Fits H X Y) (step : X (z l) ≠ X (z (l + 1))) :
    ∃ r Z, Trail.Sides H z X l r ∧ Fits H X Z ∧
      Realizes H (pulse H X (z l) (z (l + 1))) Y Z ∧
      ∀ a, Y (z a) + Y (z (a + 1)) ≠ Z (z a) + Z (z (a + 1)) ↔ a = l ∨ a = r := by
  obtain ⟨r,h⟩ := Trail.has_partner d step
  obtain ⟨Z,g,t⟩ := select int f step
  refine ⟨r,Z,h,g,t,fun a => ?_⟩
  have b := t (d.rim a)
  rw [← ends d.divides h a]
  rw [show ∀ x y : F2, x ≠ y ↔ x+y = 1 by decide +kernel,← b]
  simp [pulse]

theorem closed (ring : ∀ a, H.Adj (z a) (z (a + 1))) (int : Contour.Integrates H)
    (f : Fits H X Y) (e : H.Adj i j) (c : X i ≠ X j)
    (miss : ∀ a, ¬ Same H X i j (z a) (z (a + 1))) : Repeated H z X Y := by
  obtain ⟨Z,g,t⟩ := select int f c
  have zero (a) : Y (z a) + Y (z (a + 1)) = Z (z a) + Z (z (a + 1)) := by
    have b := t (ring a)
    rw [pulse,ite_eq_right (miss a)] at b
    exact (show ∀ x y : F2, 0 = x+y → x = y by decide +kernel) _ _ b
  let U := fun w => Z w + (Z (z 0) + Y (z 0))
  have ok : Fits H X U :=
    g.shift (Z := fun _ => Z (z 0) + Y (z 0)) (fun _ _ _ => rfl)
  have read (x y) : U x + U y = Z x + Z y :=
    (show ∀ x y a : F2, x+a+(y+a) = x+y by decide +kernel) _ _ _
  refine ⟨U,ok,funext (Trail.around ?_ ?_),?_⟩
  · exact (show ∀ a b : F2, a+(a+b) = b by decide +kernel) _ _
  · intro l ih
    have v := (read (z l) (z (l + 1))).trans (zero l).symm
    rw [show U (z l) = Y (z l) from ih] at v
    exact add_left_cancel v
  intro eq
  have flat : U i + U j = Y i + Y j :=
    congrArg Prod.snd (congrFun eq ⟨(i,j),e⟩)
  have b := t e
  rw [pulse,ite_eq_left (Same.refl _ _ _ _),← read,flat] at b
  exact (show ∀ x : F2, 1 ≠ x+x by decide +kernel) _ b

end Tracks

end
end FourColor.Augment.Local.Port.Vertex.Binary
