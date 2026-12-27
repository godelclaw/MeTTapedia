import MettapediaFourColor.StraightAlternative

/-!
# Four independent decisions at a single colour difference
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

open Window
variable {s} (t : s.Seat) {q : s.Label → Ink}

/-- A start which fails and admits no nontrivial exchange on the
quotient supplies sixteen named outcomes on its exterior. -/
def FreeTips (s : Strip G 1) (t : s.Seat) (p : V → Ink) : Prop :=
  let d := p (s.l 0) + p s.last
  d ≠ 0 ∧ ∀ mask : Fin 4 → Bool,
    ∃ (g : V → Ink) (moves : List V), moves.length ≤ 4 ∧
      g = perform s.opened d p moves ∧ Vertex.Route s.opened p g ∧
      Vertex.Proper s.opened g ∧
      ∀ i, g ((s.window t).tip i) = p ((s.window t).tip i) + if mask i then d else 0

theorem independent (ok : Vertex.Proper s.quotient q) (bad : ¬s.FixedOutside q)
    (control : s.CompleteControl t (q ∘ s.label)) : s.FreeTips t (q ∘ s.label) := by
  let p := q ∘ s.label
  let w := s.window t
  let d := p w.u + p w.b
  obtain ⟨uj,ub,jb⟩ := three_tints t ok bad
  have nz : d ≠ 0 := (ink_zero _ _).not.mpr ub
  refine ⟨nz,?_⟩
  intro mask
  let m (i : Fin 4) := if mask i then d else 0
  have pick (i) : m i = 0 ∨ m i = d := by unfold m; split <;> simp
  have legal : w.Allowed p d m := by
    exact ⟨fun h => (jb (add_left_cancel h.symm)).elim,
           fun h => (uj (add_right_cancel h)).elim⟩
  obtain ⟨l,len,a⟩ := (control d nz m pick).1.mp legal
  have path : Vertex.Route s.opened p (perform s.opened d p l) := by
    clear len a
    induction l with
    | nil => exact .refl
    | cons x _ ih => exact ih.tail ⟨_,nz,x,rfl⟩
  exact ⟨_,l,len,rfl,path,Vertex.route_proper (exposed t (s.read q ok)).1 path,a⟩

end Strip

end
end FourColor.Augment.Local.Straight
