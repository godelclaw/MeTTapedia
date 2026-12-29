import MettapediaFourColor.LocalPortWidenPanel

/-!
# The incidence of simultaneous panels along a cut
-/
namespace FourColor.Augment.Local.Port.Vertex.Widen
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube Binary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {V U : Type} {K : SimpleGraph V} {J : SimpleGraph U}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

/-- A directed cut edge names the new point adjacent to its source. -/
abbrev Stub (H : SimpleGraph W) (s : W → Bool) :=
  { e : W × W // H.Adj e.1 e.2 ∧ s e.1 ≠ s e.2 }

variable {I : Type} {s : W → Bool}

/-- The index type permits a specified set of triangular faces.
Both sides of a shared edge use the same two new vertices. -/
abbrev Site (H : SimpleGraph W) (s : W → Bool) (I : Type) :=
  W ⊕ Stub H s ⊕ (I × Option (Fin 7))

def tip {u v : W} (e : H.Adj u v) (d : s u ≠ s v) : Site H s I :=
  .inr (.inl ⟨(u,v),e,d⟩)

def ring (f : I) (i : Fin 7) : Site H s I := .inr (.inr (f,some i))
def hub (f : I) : Site H s I := .inr (.inr (f,none))

def rim (T : Face H s) : Fin 7 → Site H s I :=
  ![.inl T.l,.inl T.r,tip T.rt T.diff,tip T.rt.symm T.diff.symm,
    .inl T.t,tip T.tl (T.same.symm ▸ T.diff).symm,tip T.tl.symm (T.same.symm ▸ T.diff)]

variable (F : I → Face H s)

def assign (X : W → F2) : Site H s I → F2
  | .inl i => X i
  | .inr (.inl t) => X t.1.2
  | .inr (.inr (f, some i)) => (F f).key X (inside i)
  | .inr (.inr (f, none)) => (F f).key X centre

theorem assign_rim (T : Face H s) (X : W → F2) (i : Fin 7) :
    assign F X (rim T i) = T.key X (outside i) := by
  fin_cases i <;> rfl

theorem assign_add (X Y : W → F2) :
    assign F (X+Y) = assign F X + assign F Y := by
  funext t
  rcases t with x|(e|⟨f,_|i⟩)
  · rfl
  · rfl
  · exact (F f).key_add X Y _
  · exact (F f).key_add X Y _

inductive Side : Site H s I → Site H s I → Prop
  | old {u v} (e : H.Adj u v) (d : s u = s v) : Side (.inl u) (.inl v)
  | start {u v} (e : H.Adj u v) (d : s u ≠ s v) : Side (.inl u) (tip e d)
  | centre_edge {u v} (e : H.Adj u v) (d : s u ≠ s v) :
      Side (tip e d) (tip e.symm d.symm)
  | left (f : I) (i : Fin 7) : Side (ring f i) (rim (F f) i)
  | right (f : I) (i : Fin 7) : Side (ring f i) (rim (F f) (i+1))
  | across (f : I) (i : Fin 7) : Side (ring f i) (ring f (i+1))
  | radial (f : I) (i : Fin 7) : Side (ring f i) (hub f)

end
end FourColor.Augment.Local.Port.Vertex.Widen
