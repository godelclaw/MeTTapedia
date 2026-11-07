import MettapediaFourColor.BoundaryReleaseCoreObstruction
import MettapediaFourColor.BoundaryForcedRelease

/-!
# Actual paths realizing the boundary-release obstruction

Each forbidden pair is supplied by one actual edge, one exterior common
neighbour, or an exterior edge with two region neighbours. The same exterior
field and the same region vertices are retained across all occurrences.
Such an occurrence excludes every extension that only changes exterior
vertices to colour four. No geometric existence of an occurrence is assumed
as a universal statement.
-/
namespace FourColor.BoundaryReleaseCoreGeometry
open BoundaryReleaseCoreObstruction

variable {V : Type*} (G : SimpleGraph V) (region : Set V)
  (exterior : V → Fin 3) (place : Vertex → V)

/-- The three literal sources of a forbidden colour pair. -/
def Realizes (q : Constraint) : Prop :=
  (q.2.1 = q.2.2.2 ∧ G.Adj (place q.1) (place q.2.2.1)) ∨
  (q.2.2.2 = 3 ∧ ∃ o ∉ region,
    G.Adj o (place q.1) ∧ G.Adj o (place q.2.2.1) ∧ (exterior o).castSucc = q.2.1) ∨
  (q.2.1 = 3 ∧ ∃ o ∉ region,
    G.Adj o (place q.1) ∧ G.Adj o (place q.2.2.1) ∧ (exterior o).castSucc = q.2.2.2) ∨
  (∃ o ∉ region, ∃ p ∉ region,
    G.Adj o p ∧ G.Adj o (place q.1) ∧ G.Adj p (place q.2.2.1) ∧
    (exterior o).castSucc = q.2.1 ∧ (exterior p).castSucc = q.2.2.2)

theorem denies (C : G.Coloring (Fin 4))
    (outside : ∀ u ∉ region, C u = (exterior u).castSucc ∨ C u = 3)
    (q : Constraint) (realized : Realizes G region exterior place q) :
    ¬(C (place q.1) = q.2.1 ∧ C (place q.2.2.1) = q.2.2.2) := by
  have forced (o x : V) (ho : o ∉ region) (edge : G.Adj o x)
      (same : C x = (exterior o).castSucc) : C o = 3 := by
    rcases outside o ho with old | fourth
    · exact (C.valid edge (old.trans same.symm)).elim
    · exact fourth
  rintro ⟨left,right⟩
  rcases realized with ⟨same,edge⟩ | ⟨four,o,ho,ox,oy,col⟩ |
    ⟨four,o,ho,ox,oy,col⟩ | ⟨o,ho,p,hp,op,ox,py,co,cp⟩
  · exact C.valid edge (left.trans (same.trans right.symm))
  · have release := forced o (place q.1) ho ox (left.trans col.symm)
    exact C.valid oy (release.trans (right.trans four).symm)
  · have release := forced o (place q.2.2.1) ho oy (right.trans col.symm)
    exact C.valid ox (release.trans (left.trans four).symm)
  · have first := forced o (place q.1) ho ox (left.trans co.symm)
    have second := forced p (place q.2.2.1) hp py (right.trans cp.symm)
    exact C.valid op (first.trans second.symm)

/-- One actual shared occurrence excludes every old-or-four exterior
extension, regardless of the chosen interior colours. -/
theorem no_extension
    (occurrence : ∀ q ∈ constraints, Realizes G region exterior place q)
    (C : G.Coloring (Fin 4))
    (outside : ∀ u ∉ region, C u = (exterior u).castSucc ∨ C u = 3) : False :=
  no_field (fun i => C (place i)) fun q member =>
    denies G region exterior place C outside q (occurrence q member)

end FourColor.BoundaryReleaseCoreGeometry
