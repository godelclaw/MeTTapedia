import MettapediaFourColor.StraightProjection

/-!
# One whole Kempe component can release an arbitrarily long row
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
variable (s : Strip G n) (q : s.Label → Ink) (a : Ink)

def Rear := a ≠ q (s.label (s.l 0)) ∧ a ≠ q (s.label s.z) ∧ a ≠ q (s.label s.w)

def FixedOutside :=
  ∃ g : G.Coloring Ink, ∀ v, s.Off v → g v = q (s.label v)

def Hits (d : Ink) (t : s.Label) (v : V) :=
  (Vertex.chains s.quotient q d).Reachable t (s.label v)

variable {s q a} (ok : Vertex.Proper s.quotient q) (pos : 0 < n) (rear : s.Rear q a)

include ok pos rear in
theorem exchange (d : Ink) (nz : d ≠ 0) (cross : d ≠ a + q (s.label (s.l 0)))
    (t : s.Label) (first : ¬s.Hits q d t (s.l 0))
    (back : ¬s.Hits q d t s.z) (other : ¬s.Hits q d t s.w)
    (touch : ∃ i ≤ n, s.Hits q d t (s.l i)) :
    s.FixedOutside q ∨ ∃ r, Vertex.Step s.quotient q r ∧
      Vertex.Proper s.quotient r ∧ s.FixedOutside r := by
  let r := Vertex.flip s.quotient q d t
  have good : Vertex.Proper s.quotient r := Vertex.flip_proper ok
  have fixed (v) (k : ¬ s.Hits q d t v) : r (s.label v) = q (s.label v) := by
    change ¬ (Vertex.chains s.quotient q d).Reachable t (s.label v) at k
    simp [r,Vertex.flip,k]
  have next : s.Rear r a := by
    unfold Rear
    rw [fixed _ first,fixed _ back,fixed _ other]
    exact rear
  have p := s.read q ok
  have p' := s.read r good
  have hit : ∃ i ≤ n, r (s.label (s.l i)) = q (s.label (s.l i)) + d := by
    obtain ⟨i,u,k⟩ := touch
    change (Vertex.chains s.quotient q d).Reachable t (s.label (s.l i)) at k
    exact ⟨i,u,by simp [r,Vertex.flip,k]⟩
  rcases release (s.rails p rear.1) (s.rails p' next.1) (fixed _ first) nz cross hit
    (q (s.label s.last)) (r (s.label s.last)) with ⟨f,row,stop⟩|⟨f,row,stop⟩
  · obtain ⟨g,e,_⟩ := s.restore p pos row rear.1 rear.2.1 rear.2.2 stop
    exact .inl ⟨g,e⟩
  obtain ⟨g,e,_⟩ := s.restore p' pos row next.1 next.2.1 next.2.2 stop
  exact .inr ⟨r,⟨d,nz,t,rfl⟩,good,g,e⟩

end Strip

end
end FourColor.Augment.Local.Straight
