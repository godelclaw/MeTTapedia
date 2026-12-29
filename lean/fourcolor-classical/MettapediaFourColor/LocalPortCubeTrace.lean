import MettapediaFourColor.LocalPortCubePhase

/-!
# Counting cuts of an original colour chain modulo two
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

variable {r : W → Ink} {a : Ink} {w : W → W → F2}

/-- A return occurs on an edge when its original direction is used
to change it. The edge must have changed before this can happen. -/
def cut (p q r : W → Ink) (a : Ink) (i j : W) : F2 :=
  if name p i j = a ∧ name q i j ≠ name r i j then 1 else 0

def bitChange (q r : W → Ink) (a : Ink) (i : W) : F2 :=
  if a = ink 3 ∧ q i ≠ r i then 1 else 0

/-- The extra cut term records exactly the third side of a triangle
of edge names. Crossing either of the other sides just toggles the
corresponding direction bit. -/
theorem Phase.parity (ok : Vertex.Proper H p) (now : Vertex.Proper H q)
    (phase : Phase H q r a) {i j} (ij : H.Adj i j) :
    flag p r (ink 3) i j + cut p q r a i j =
      flag p q (ink 3) i j + (bitChange q r a i + bitChange q r a j) := by
  have law : ∀ x y v a : Ink, x ≠ 0 → y ≠ 0 → v ≠ 0 → (y = v ∨ y+a = v) →
      pulse (ink 3) x v + (if x = a ∧ y ≠ v then 1 else 0) =
      pulse (ink 3) x y + (if a = ink 3 ∧ y ≠ v then 1 else 0) := by decide +kernel
  have seen : bitChange q r a i + bitChange q r a j =
      if a = ink 3 ∧ name q i j ≠ name r i j then 1 else 0 :=
    (show ∀ x y z u a : Ink, (x = z ∨ x+a = z) → (y = u ∨ y+a = u) →
      ((if a = ink 3 ∧ x ≠ z then 1 else 0) : F2) + (if a = ink 3 ∧ y ≠ u then 1 else 0)
      = if a = ink 3 ∧ x+y ≠ z+u then 1 else 0 by decide +kernel)
      _ _ _ _ _ (phase.2.2 i) (phase.2.2 j)
  rw [flags,flags,seen]
  exact law _ _ _ _ (regular.mpr (ok ij)) (regular.mpr (now ij))
    (regular.mpr (phase.2.1 ij)) (phase.names i j)

inductive Trace (H : SimpleGraph W) (p : W → Ink) : (W → Ink) → (W → W → F2) → Prop
  | start : Trace H p p 0
  | next {q r : W → Ink} {w : W → W → F2} {a : Ink} :
      Trace H p q w → Phase H q r a → Trace H p r (w + cut p q r a)

theorem Trace.finish (ok : Vertex.Proper H p) (h : Trace H p q w) : Vertex.Proper H q := by
  cases h with
  | start => exact ok
  | next _ phase => exact phase.2.1

theorem Trace.route [Finite W] (ok : Vertex.Proper H p) (h : Trace H p q w) :
    Vertex.Route H p q := by
  induction h with
  | start => exact .refl
  | next h phase ih => exact ih.trans (phase.route (h.finish ok))

theorem trace_of_route (ok : Vertex.Proper H p) (h : Vertex.Route H p q) :
    ∃ w, Trace H p q w := by
  induction h with
  | refl => exact ⟨_,.start⟩
  | tail h s ih =>
    obtain ⟨a,nz,i,rfl⟩ := s
    obtain ⟨w,e⟩ := ih
    refine ⟨_,.next e (a := a) ⟨nz,Vertex.flip_proper (route_proper ok h),?_⟩⟩
    intro j
    unfold Vertex.flip
    split <;> simp

end
end FourColor.Augment.Local.Port.Vertex.Cube
