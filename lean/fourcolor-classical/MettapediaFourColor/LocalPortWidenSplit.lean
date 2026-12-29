import MettapediaFourColor.LocalPortWidenSeam

/-!
# The exact set of old observations after an arbitrary cut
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

variable {I : Type} {s : W → Bool} (F : I → Face H s)

def Seam.paint (L : Seam H s p) (h : I → Ink) (r : I → Fin 7 → Ink) :
    Site H s I → Ink
  | .inl i => p i
  | .inr (.inl e) => L.mark e.1.1 e.1.2
  | .inr (.inr (f, none)) => h f
  | .inr (.inr (f, some i)) => r f i

variable (L : Seam H s p) (h : I → Ink) (r : I → Fin 7 → Ink)

theorem Seam.rim (T : Face H s) (i : Fin 7) :
    L.paint h r (Widen.rim T i) = L.row T i := by
  fin_cases i <;> rfl

theorem Seam.sound (ok : Vertex.Proper (splitGraph H s) p)
    (panels : ∀ f, Cap (L.row (F f)) (h f) (r f)) :
    Vertex.Proper (widened F) (L.paint h r) := by
  have oriented {i j} (e : Side F i j) : L.paint h r i ≠ L.paint h r j := by
    cases e with
    | old e g => exact ok ⟨e,g⟩
    | start e g => exact (L.left e g).symm
    | centre_edge e g => exact L.across e g
    | left f i =>
      rw [L.rim]
      exact (panels f i).2.1
    | right f i =>
      rw [L.rim]
      exact (panels f i).2.2.1
    | across f i => exact (panels f i).2.2.2
    | radial f i => exact (panels f i).1
  intro i j e
  exact e.elim oriented fun g => (oriented g).symm

/-- All panels are solved together with the same marked cut edges. -/
theorem Seam.complete (ok : Vertex.Proper (splitGraph H s) p) :
    ∃ q, Vertex.Proper (widened F) q ∧ (∀ i, q (.inl i) = p i) ∧
      ∀ (i j : W) (e : H.Adj i j) (g : s i ≠ s j), q (tip e g) = L.mark i j := by
  choose h r t using fun f => L.panel (F f) ok
  exact ⟨_,L.sound F h r ok t,fun _ => rfl,fun _ _ _ _ => rfl⟩

theorem split_iff :
    (∃ q, Vertex.Proper (widened F) q ∧ q ∘ Sum.inl = p) ↔
      Vertex.Proper (splitGraph H s) p := by
  constructor
  · rintro ⟨q,h,rfl⟩ i j e
    exact h (show (widened F).Adj (.inl i) (.inl j) from .inl (.old e.1 e.2))
  intro ok
  obtain ⟨q,g,old,_⟩ := (seam H s p).complete F ok
  exact ⟨q,g,funext old⟩

theorem independent (l r : W → Ink)
    (hl : ∀ ⦃i j⦄, H.Adj i j → s i = false → s j = false → l i ≠ l j)
    (hr : ∀ ⦃i j⦄, H.Adj i j → s i = true → s j = true → r i ≠ r j) :
    ∃ q, Vertex.Proper (widened F) q ∧
      ∀ v, q (.inl v) = if s v then r v else l v := by
  let t (i : W) := if s i then r i else l i
  have ok : Vertex.Proper (splitGraph H s) t := by
    intro i j e
    cases h : s i with
    | false =>
      have g := e.2.symm.trans h
      simpa only [t,h,g,Bool.false_eq_true,ite_false] using hl e.1 h g
    | true =>
      have g := e.2.symm.trans h
      simpa only [t,h,g,ite_true] using hr e.1 h g
  obtain ⟨q,proper,eq⟩ := (split_iff F).mpr ok
  exact ⟨q,proper,fun v => congrFun eq v⟩

end
end FourColor.Augment.Local.Port.Vertex.Widen
