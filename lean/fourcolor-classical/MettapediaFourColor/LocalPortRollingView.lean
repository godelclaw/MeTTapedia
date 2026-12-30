import MettapediaFourColor.LocalPortJoin
import MettapediaFourColor.LocalPortMomentClass

/-!
# Three exchange diagrams from one colouring

Only the choice of origin in the palette is suppressed. Each
nonzero difference has its own set of available switches. After
a switch the diagram at that difference stays fixed. The other
two must again come from one common colouring.
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

abbrev Mask (k : ℕ) := Fin k → F2

structure View (k : ℕ) where
  word : Word k
  can : Ink → Mask k → Prop

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {a : Ink} {t : Mask k}

def relative (w : Word k) : Word k := fun i => w i + w 0

def see (H : SimpleGraph W) (z : Fin k → W) (p : W → Ink) : View k where
  word := relative (p ∘ z)
  can a t := a ≠ 0 ∧ Admits H p a z t

def Typing (s : View k) : Prop :=
  s.word 0 = 0 ∧ RimWord.Proper s.word ∧ (∀ t, ¬s.can 0 t) ∧
  ∀ a, a ≠ 0 → ∃ m, Diagram s.word a m ∧ ∀ t, s.can a t ↔ Selects m t

def Consistent (X : Set (View k)) : Prop :=
  ∀ ⦃s⦄, s ∈ X → ∀ ⦃a t⦄, a ≠ 0 → t 0 = 0 → s.can a t →
    ∃ r ∈ X, r.word = paint s.word a t ∧ r.can a = s.can a

/-- The greatest set closed under all indicated exchanges inside X. -/
def close (X : Set (View k)) : Set (View k) :=
  {s | ∃ Y, s ∈ Y ∧ Y ⊆ X ∧ Consistent Y}

theorem close_sub (X : Set (View k)) : close X ⊆ X := by
  rintro s ⟨_, mem, sub, _⟩
  exact sub mem

theorem close_consistent (X : Set (View k)) : Consistent (close X) := by
  rintro s ⟨Y, mem, sub, h⟩ a t nz origin yes
  obtain ⟨r, hr, good⟩ := h mem nz origin yes
  exact ⟨r, ⟨Y, hr, sub, h⟩, good⟩

theorem goes {X Y : Set (View k)} (s : Consistent X) (sub : X ⊆ Y) :
    X ⊆ close Y := fun _ h => ⟨X, h, sub, s⟩

theorem shifted (nz : a ≠ 0) (x y c : Ink) :
    bit a (x+c) = bit a (y+c) ↔ bit a x = bit a y :=
  (show ∀ a : Ink, a ≠ 0 → ∀ x y c : Ink,
    bit a (x+c) = bit a (y+c) ↔ bit a x = bit a y by decide +kernel) a nz x y c

theorem typed (d : PlanarCuts H z) (ok : Vertex.Proper H p) :
    Typing (see H z p) := by
  refine ⟨?_, ?_, fun _ e => e.1 rfl, ?_⟩
  · exact (show ∀ x : Ink, x+x = 0 by decide +kernel) _
  · intro i
    exact fun h => ok (d.rim i) (add_right_cancel h)
  intro a nz
  obtain ⟨m, e, _⟩ := d.read (p := p) (a := a)
  refine ⟨m, ⟨e.1.inv, ?_, ?_, e.1.nested⟩, fun t => ?_⟩
  · intro i
    rw [e.1.moved]
    simp only [Turn, see, relative, ne_eq, shifted nz]
  · intro i mv eq
    exact e.1.reversed i mv ((shifted nz _ _ _).mp eq)
  · change a ≠ 0 ∧ (∃ b, Flat H p a b ∧ b ∘ z = t) ↔ _
    rw [and_iff_right nz, e.selects, d.allows_iff]

theorem retain (ok : Vertex.Proper H p) (nz : a ≠ 0) (r : sweep H a p q) :
    (see H z q).can a = (see H z p).can a := by
  obtain ⟨b, _, rfl⟩ := r.read ok nz
  funext t
  simp only [see, Admits, Flat, paint_bit]

def actual (H : SimpleGraph W) (z : Fin k → W) (P : (W → Ink) → Prop) : Set (View k) :=
  {s | ∃ p, Vertex.Proper H p ∧ P p ∧ see H z p = s}

theorem actual_consistent [Finite W] {P : (W → Ink) → Prop} (st : Stable H P) :
    Consistent (actual H z P) := by
  rintro s ⟨p, ok, mem, rfl⟩ a t nz orig ⟨_, b, fb, rfl⟩
  have r := fb.run ok nz
  refine ⟨_, ⟨paint p a b, Vertex.route_proper ok (r.route nz),
    (st ok (r.route nz)).mpr mem, rfl⟩, ?_, retain ok nz r⟩
  funext i
  change b (z 0) = 0 at orig
  simp only [see, relative, Function.comp_apply, paint, orig, ite_true]
  split <;> first | rfl | exact add_right_comm _ _ _

end
end FourColor.Augment.Local.Port.Dual.Rolling
