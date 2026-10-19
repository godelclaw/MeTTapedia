import Mettapedia.GraphTheory.FourColor.GoertzelV24PortTangleGluing

/-! # Closing paired ports as literal edges

Wire closure adds no vertices. It promotes two labelled half-edges to
the halves of one internal edge, retaining both values and requiring their
equality. The colouring equivalence keeps the complete witness.
-/

namespace Mettapedia.GraphTheory.FourColor.PortTangleWireClosure

open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I B W : Type}

def coordinates : ((I ⊕ (W × Bool)) ⊕ B) ≃ I ⊕ (B ⊕ (W × Bool)) where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr w) => .inr (.inr w)
    | .inr b => .inr (.inl b)
  invFun
    | .inl i => .inl (.inl i)
    | .inr (.inl b) => .inr b
    | .inr (.inr w) => .inl (.inr w)
  left_inv := by rintro ((i|w)|b) <;> rfl
  right_inv := by rintro (i|(b|w)) <;> rfl

variable (T : PortTangle V I (B ⊕ (W × Bool)))
  (separate : ∀ w, T.vert (.inr (.inr (w,false)))≠T.vert (.inr (.inr (w,true))))

def closed : PortTangle V (I ⊕ (W × Bool)) B where
  vert := T.vert ∘ coordinates
  alpha
    | .inl i => .inl (T.alpha i)
    | .inr (w,s) => .inr (w,!s)
  alpha_involutive := by rintro (i|⟨w,s⟩) <;> simp [T.alpha_involutive]
  alpha_fixfree := by
    rintro (i|⟨w,s⟩)
    · exact fun h => T.alpha_fixfree i (Sum.inl.inj h)
    · cases s <;> simp
  no_self_loops := by
    rintro (i|⟨w,s⟩)
    · exact T.no_self_loops i
    · cases s
      · exact separate w
      · exact (separate w).symm

def close (c : Coloring T)
    (same : ∀ w, word c (.inr (w,true))=word c (.inr (w,false))) :
    Coloring (closed T separate) where
  color := c.color ∘ coordinates
  invariant := by
    rintro (i|⟨w,s⟩)
    · exact c.invariant i
    · cases s
      · exact same w
      · exact (same w).symm

theorem close_proper (c : Coloring T) (proper : IsProper c)
    (same : ∀ w, word c (.inr (w,true))=word c (.inr (w,false))) :
    IsProper (close T separate c same) :=
  ⟨fun d => proper.1 _,fun d e vertex ne =>
    proper.2 _ _ vertex (coordinates.injective.ne ne)⟩

@[simp] theorem close_word (c : Coloring T)
    (same : ∀ w, word c (.inr (w,true))=word c (.inr (w,false))) (b : B) :
    word (close T separate c same) b=word c (.inl b) := rfl

def expose (c : Coloring (closed T separate)) : Coloring T where
  color := c.color ∘ coordinates.symm
  invariant i := c.invariant (.inl i)

theorem expose_proper (c : Coloring (closed T separate)) (proper : IsProper c) :
    IsProper (expose T separate c) := by
  refine ⟨fun d => proper.1 _,?_⟩
  intro d e vertex ne
  apply proper.2 (coordinates.symm d) (coordinates.symm e)
  · change T.vert (coordinates (coordinates.symm d))=T.vert (coordinates (coordinates.symm e))
    simpa only [Equiv.apply_symm_apply] using vertex
  · exact coordinates.symm.injective.ne ne

theorem exposed_wire (c : Coloring (closed T separate)) (w : W) :
    word (expose T separate c) (.inr (w,true))=
      word (expose T separate c) (.inr (w,false)) := c.invariant (.inr (w,false))

@[simp] theorem expose_word (c : Coloring (closed T separate)) (b : B) :
    word (expose T separate c) (.inl b)=word c b := rfl

theorem expose_close (c : Coloring T)
    (same : ∀ w, word c (.inr (w,true))=word c (.inr (w,false))) :
    expose T separate (close T separate c same)=c := by
  apply Coloring.ext'
  funext d
  exact congrArg c.color (coordinates.apply_symm_apply d)

theorem close_expose (c : Coloring (closed T separate)) :
    close T separate (expose T separate c) (exposed_wire T separate c)=c := by
  apply Coloring.ext'
  funext d
  exact congrArg c.color (coordinates.symm_apply_apply d)

/-- Exact fibres over the surviving boundary, with all paired wire values
retained jointly. This is a witness equivalence, not just an existence test. -/
def coloringEquiv (x : B → Color) : Col (closed T separate) x ≃
    {c : Coloring T // IsProper c ∧
      (∀ w, word c (.inr (w,true))=word c (.inr (w,false))) ∧
      ∀ b, word c (.inl b)=x b} where
  toFun c := ⟨expose T separate c.val,expose_proper T separate c.val c.property.1,
    exposed_wire T separate c.val,fun b => congrFun c.property.2 b⟩
  invFun c := ⟨close T separate c.val c.property.2.1,
    close_proper T separate c.val c.property.1 c.property.2.1,
    funext c.property.2.2⟩
  left_inv c := Subtype.ext (close_expose T separate c.val)
  right_inv c := Subtype.ext (expose_close T separate c.val c.property.2.1)

end Mettapedia.GraphTheory.FourColor.PortTangleWireClosure
