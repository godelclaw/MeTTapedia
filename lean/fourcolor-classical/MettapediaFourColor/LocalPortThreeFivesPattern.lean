import MettapediaFourColor.LocalPortThreeFivesChoice

/-!
# A description without addresses of the six-site requests

The corners are 0, 2 and 4. Read the other sites opposite the
corners. With one corner colour the rim alternates. With two,
the opposite sites agree or the unmatched corner agrees with
its opposite. With three, two or more diameters agree.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

abbrev Pattern (a b c d e f : Ink) :=
  if a = c ∧ c = e then b = d ∧ d = f
  else if a = c ∨ c = e ∨ e = a then
    (b = d ∧ d = f) ∨ (a = c ∧ b = e) ∨ (c = e ∧ d = a) ∨ (e = a ∧ f = c)
  else (a = d ∧ c = f) ∨ (a = d ∧ e = b) ∨ (c = f ∧ e = b)

abbrev Request (w : Word 6) :=
  Proper w ∧ Pattern (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)

theorem rename (w : Word 6) (f : Ink → Ink) (inj : Function.Injective f) :
    Request (f ∘ w) ↔ Request w := by
  simp only [Request,Proper,Pattern,Function.comp_apply,ne_eq,inj.eq_iff]

set_option maxRecDepth 8192 in
private theorem read : ∀ a b c d : Ink, Proper ![0,a,b,c,d,ink 1] →
    (Pattern 0 a b c d (ink 1) ↔ ¬Seen first ![0,a,b,c,d,ink 1]) := by
  unfold Seen Read
  decide +kernel

theorem classification {w : Word 6} (root : Fixed.Anchored w) :
    Request w ↔ Live w := by
  have e : ![0,w 1,w 2,w 3,w 4,ink 1] = w := by
    funext j
    fin_cases j <;> first | rfl | exact root.1.symm | exact root.2.symm
  have h : Proper w → (Pattern (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) ↔ ¬Seen first w) := by
    rw [← e]
    exact read _ _ _ _
  exact ⟨fun u => ⟨root,u.1,(h u.1).mp u.2⟩,
    fun u => ⟨u.2.1,(h u.2.1).mpr u.2.2⟩⟩

def normal (w : Word 6) := Moment.fix (w 0) (w 5) ∘ w

theorem anchors {w : Word 6} (ok : Proper w) : Fixed.Anchored (normal w) :=
  ⟨Moment.fix_first _ _,Moment.fix_next (show w 0 ≠ w 5 from (ok 5).symm)⟩

theorem normalized {w : Word 6} (ok : Proper w) : Request w ↔ Live (normal w) :=
  (rename _ _ (Moment.fix_inj _ _)).symm.trans (classification (anchors ok))

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
