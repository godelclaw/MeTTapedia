import MettapediaFourColor.LocalPortCubeFace

/-!
# A single binary potential detects independent exchanges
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

abbrev Box := F2 × F2 × F2

def top : Box := (1,1,1)

/-- The three coordinates act in the three distinct nonzero directions. -/
def act (m s : Box) : Ink :=
  (m.2.1 * s.2.1 + m.2.2 * s.2.2, m.1 * s.1 + m.2.2 * s.2.2)

def view (p : W → Ink) (m : W → Box) (s : Box) (i : W) := p i + act (m i) s

def Independent (H : SimpleGraph W) (p q : W → Ink) : Prop :=
  ∃ m : W → Box, view p m top = q ∧ ∀ s, Vertex.Proper H (view p m s)

def unit (e : Ink) : Box :=
  (if e = ink 1 then 1 else 0, if e = ink 2 then 1 else 0, if e = ink 3 then 1 else 0)

def lift (d : Ink) (u : F2) : Box := (d.2 + u,d.1 + u,u)

theorem edge {m : W → Box} {s : Box} {i j : W} :
    name (view p m s) i j = name p i j + act (m i + m j) s := by
  unfold name view
  rw [add_add_add_comm]
  exact congrArg _ ((show ∀ x y s : Box, act x s + act y s = act (x+y) s by
    decide +kernel) _ _ _)

theorem cube_corner {x : Ink} {m : Box} :
    (∀ s : Box, x + act m s ≠ 0) ↔
      x ≠ 0 ∧ x + act m top ≠ 0 ∧ m = unit (act m top) :=
  (show ∀ x : Ink, ∀ m : Box, (∀ s : Box, x + act m s ≠ 0) ↔
      x ≠ 0 ∧ x + act m top ≠ 0 ∧ m = unit (act m top) by decide +kernel) _ _

theorem regular {i j : W} : name p i j ≠ 0 ↔ p i ≠ p j :=
  (show ∀ x y : Ink, x+y ≠ 0 ↔ x ≠ y by decide +kernel) _ _

theorem potentials (ind : Independent H p q) {a : Ink} (nz : a ≠ 0) :
    ∃ b, Marks H p q a b := by
  obtain ⟨m,rfl,good⟩ := ind
  let bit := fun w : Box => if a = ink 1 then w.1 else if a = ink 2 then w.2.1 else w.2.2
  refine ⟨bit ∘ m,?_⟩
  intro i j ij
  have clear (s) : name p i j + act (m i + m j) s ≠ 0 := by
    rw [← edge]
    exact regular.mpr (good s ij)
  have law := (cube_corner.mp clear).2.2
  rw [flags,edge]
  have add := (show ∀ x y : Ink, x+(x+y)=y by decide +kernel) (name p i j) (act (m i + m j) top)
  rw [add]
  change bit (m i) + bit (m j) = _
  have split : bit (m i) + bit (m j) = bit (m i + m j) := by
    unfold bit
    split_ifs <;> rfl
  rw [split,law]
  generalize act (m i + m j) top = d
  unfold bit
  exact (show ∀ a d : Ink, a ≠ 0 →
    (if a = ink 1 then (unit d).1 else if a = ink 2 then (unit d).2.1 else (unit d).2.2) =
    if act (unit d) top = a then 1 else 0 by decide +kernel) a d nz

end
end FourColor.Augment.Local.Port.Vertex.Cube
