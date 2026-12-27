import MettapediaFourColor.StraightExchange

/-!
# A necessary connectivity pattern on each contracted strip
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation
open FourColor.Augment.Local.Port
attribute [local instance] Classical.propDecidable
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} {G : SimpleGraph V} {n : ℕ}

namespace Strip
variable (s : Strip G n)

/-- At every station, for either shift across the palette partition,
the actual component must reach the back triangle. -/
def Locked (q : s.Label → Ink) (a : Ink) :=
  ∀ d : Ink, d ≠ 0 → d ≠ a + q (s.label (s.l 0)) → ∀ i ≤ n,
    let start := s.label (s.l i)
    s.Hits q d start (s.l 0) ∨ s.Hits q d start s.z ∨ s.Hits q d start s.w

variable {s} {q : s.Label → Ink} {a : Ink}

theorem lock (ok : Vertex.Proper s.quotient q) (pos : 0 < n) (rear : s.Rear q a)
    (miss : ¬ s.FixedOutside q)
    (stuck : ∀ r, Vertex.Step s.quotient q r → Vertex.Proper s.quotient r →
      ¬s.FixedOutside r) : s.Locked q a := by
  intro d nz cross i u
  let t := s.label (s.l i)
  by_cases first : s.Hits q d t (s.l 0)
  · exact .inl first
  by_cases back : s.Hits q d t s.z
  · exact .inr (.inl back)
  right
  right
  by_contra other
  have meet : ∃ j ≤ n, s.Hits q d t (s.l j) := ⟨i,u,.refl _⟩
  rcases exchange ok pos rear d nz cross t first back other meet with h|⟨r,l,p,g⟩
  · exact miss h
  exact stuck r l p g

variable (s) [Finite V] [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) (con : G.Connected)

include geo con in
theorem necessary (small : Region.Supply G) (pos : 0 < n)
    (no : ¬ Nonempty (G.Coloring Ink)) :
    (∃ q, Vertex.Proper s.quotient q) ∧
    ∀ q, Vertex.Proper s.quotient q → (∃ a, s.Rear q a) ∧
      ∀ a, s.Rear q a → s.Locked q a ∧
        ¬ Repeat (q ∘ s.label ∘ s.l) a n ∧
          q (s.label s.last) + q (s.label (s.l n)) = a + q (s.label (s.l 0)) := by
  constructor
  · obtain ⟨p,h⟩ := s.paint geo con small
    obtain ⟨w,ok,_⟩ := s.descend p h
    exact ⟨w,ok⟩
  intro q ok
  have miss (r) : ¬ s.FixedOutside r := fun ⟨g,_⟩ => no ⟨g⟩
  constructor
  · exact spare _ _ _
  intro a rear
  refine ⟨lock ok pos rear (miss _) (fun r _ _ => miss r),?_⟩
  have h := s.read q ok
  have eq := fill_iff (s.rails h rear.1) (b := q (s.label s.last))
  have fail : ¬ (Repeat (q ∘ s.label ∘ s.l) a n ∨
      q (s.label s.last) + q (s.label (s.l n)) ≠ a + q (s.label (s.l 0))) := by
    intro e
    obtain ⟨r,w,l⟩ := eq.mpr e
    obtain ⟨g,_⟩ := s.restore h pos w rear.1 rear.2.1 rear.2.2 l
    exact no ⟨g⟩
  exact ⟨(not_or.mp fail).1,not_not.mp (not_or.mp fail).2⟩

end Strip

end
end FourColor.Augment.Local.Straight
