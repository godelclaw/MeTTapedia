import MettapediaFourColor.LocalPortWidenSplit
import MettapediaFourColor.PlaneDrawing

/-!
# The original pieces as a strictly smaller subdrawing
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

theorem Side.retained {x y : W}
    (e : Side F (.inl x) (.inl y)) : (splitGraph H s).Adj x y := by
  cases e with
  | old e h => exact ⟨e,h⟩

/-- Nothing else is added among original vertices. -/
def pieces : splitGraph H s ↪g widened F where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by
    intro x y
    constructor
    · rintro (e|e)
      · exact Side.retained _ e
      · exact (Side.retained _ e).symm
    exact fun e => .inl (.old e.1 e.2)

theorem injection : Function.Injective (pieces F).toHom.mapDart := by
  intro d e h
  exact Dart.ext _ _ (Prod.ext
    ((pieces F).injective (congrArg (fun t => t.toProd.1) h))
    ((pieces F).injective (congrArg (fun t => t.toProd.2) h)))

/-- Retain a vertex and its incident paths precisely when they
belong to the smaller graph. -/
def smaller (D : PlaneDrawing (widened F)) : PlaneDrawing (splitGraph H s) where
  position := D.position ∘ (pieces F)
  position_injective := D.position_injective.comp (pieces F).injective
  path d := D.path ((pieces F).toHom.mapDart d)
  path_injective d := D.path_injective _
  path_symm d := D.path_symm ((pieces F).toHom.mapDart d)
  interior_no_vertex d t h v := D.interior_no_vertex _ t h _
  interior_overlap d e x y h g eq := by
    rcases D.interior_overlap _ _ x y h g eq with t|t
    · exact .inl (injection F t)
    · exact .inr (injection F t)

theorem fewer [Finite W] [Finite I] {i j : W} (e : H.Adj i j) (d : s i ≠ s j) :
    Nat.card (splitGraph H s).Dart < Nat.card (widened F).Dart := by
  classical
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite (Site H s I)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_not_surjective _ (injection F) ?_
  intro cover
  obtain ⟨p,h⟩ := cover ⟨(.inl i,tip e d),.inl (.start e d)⟩
  have contra : (Sum.inl p.snd : Site H s I) = tip e d := congrArg (fun t => t.toProd.2) h
  cases contra

/-- The drawing, strict dart comparison and a right inverse on
all complete witnesses are available together. -/
theorem descent [Finite W] [Finite I] {i j : W} (e : H.Adj i j) (d : s i ≠ s j)
    (D : PlaneDrawing (widened F)) :
    Nonempty (PlaneDrawing (splitGraph H s)) ∧
    Nat.card (splitGraph H s).Dart < Nat.card (widened F).Dart ∧
    ∀ q, Vertex.Proper (splitGraph H s) q →
      ∃ r, Vertex.Proper (widened F) r ∧ r ∘ Sum.inl = q :=
  ⟨⟨smaller F D⟩,fewer F e d,fun _ => (split_iff F).mpr⟩

end
end FourColor.Augment.Local.Port.Vertex.Widen
