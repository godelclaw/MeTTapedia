import MettapediaFourColor.StraightCompress

/-!
# The exact limit of one split on the original map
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
variable (s : Strip G 1)

/-- The two centres may take arbitrary new colours. Every other
vertex must stay within its assigned pair for one common split. -/
def SameSplit (q : s.Label → Ink) :=
  ∃ (d : Ink) (g : G.Coloring Ink), d ≠ 0 ∧
    ∀ x, s.Off x → g x = q (s.label x) ∨ g x = q (s.label x) + d

def Tests (t : s.Seat) (q : s.Label → Ink) :=
  let w := s.window t
  let p := q ∘ s.label
  (w.Aligned p ∧ w.Links p) ∨ (w.mirror.Aligned p ∧ w.mirror.Links p)

variable {s} (t : s.Seat) {q : s.Label → Ink}

theorem confined (h : s.Once q) : s.SameSplit q := by
  obtain ⟨r,k,g,out⟩ := h
  rcases k with rfl|⟨d,nz,x,rfl⟩
  · exact ⟨(0,1),g,by decide,fun v o => .inl (out v o)⟩
  refine ⟨d,g,nz,fun v o => ?_⟩
  rw [out v o]
  unfold Vertex.flip
  split <;> simp

include t

theorem single_split (ok : Vertex.Proper s.quotient q) :
    s.SameSplit q ↔ s.Once q := by
  refine ⟨?_,confined⟩
  rintro ⟨d,g,nz,agree⟩
  let f (v) := if s.Off v then g v else q (s.label v)
  have out (v) (l : s.Off v) : g v = f v := by simp [f,l]
  have ok' : Vertex.Proper s.opened f := by
    intro v w h
    rw [← out _ h.2.1,← out _ h.2.2]
    exact g.valid h.1
  have shift : Window.Within (q ∘ s.label) f d := by
    intro i
    unfold f
    split
    next h => exact agree _ h
    exact .inl rfl
  have h := exposed t (s.read q ok)
  exact compress t ok (Window.quick_of_within h.1 h.2 ok' shift nz
    (agrees t out ⟨_,_,fit_of_complete t g⟩))

theorem test_iff (ok : Vertex.Proper s.quotient q) :
    ¬s.SameSplit q ↔ s.Tests t q := by
  have h := exposed t (s.read q ok)
  rw [single_split t ok,once_iff t ok,Window.decision h.1 h.2]
  rfl

theorem obtain_colour (ok : Vertex.Proper s.quotient q) (open_path : ¬s.Tests t q) :
    ∃ (r : s.Label → Ink) (g : G.Coloring Ink), (r = q ∨ Vertex.Step s.quotient q r) ∧
      Vertex.Proper s.quotient r ∧ ∀ x, s.Off x → g x = r (s.label x) := by
  have hit := Classical.byContradiction fun k => open_path ((test_iff t ok).mp k)
  obtain ⟨r,h,g,out⟩ := (single_split t ok).mp hit
  refine ⟨r,g,h,?_,out⟩
  rcases h with rfl|⟨_,_,_,rfl⟩
  · exact ok
  exact Vertex.flip_proper ok

end Strip

end
end FourColor.Augment.Local.Straight
