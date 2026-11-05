import MettapediaFourColor.PolygonHoleBatchWitness

/-!
# A preserved exterior can obstruct every polygon filling in a region

In a proper three-colouring, the opposite vertices of two triangles
sharing an edge have equal colours. Chaining these equalities between
adjacent vertices certifies non-three-colourability without a search over
colourings. Any joint filling confined to the complementary region must
preserve this obstruction and therefore cannot have an Eulerian output.
-/
namespace FourColor.TriangleColourPropagation
open Mettapedia.GraphTheory.FourColor EulerianSphere PolygonHoleBatch
open GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} (G : SimpleGraph V)

def SameThird (x y : V) : Prop := ∃ a b,
  G.Adj a b ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj y a ∧ G.Adj y b

theorem third_unique (a b c d : Fin 3) (ab : a ≠ b)
    (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) : c = d := by
  revert a b c d
  decide +kernel

theorem same_colour (C : G.Coloring (Fin 3)) {x y : V} (pair : SameThird G x y) : C x = C y := by
  obtain ⟨a,b,ab,xa,xb,ya,yb⟩ := pair
  exact third_unique (C a) (C b) (C x) (C y)
    (C.valid ab) (C.valid xa) (C.valid xb) (C.valid ya) (C.valid yb)

theorem propagated_colour (C : G.Coloring (Fin 3)) {x y : V}
    (chain : Relation.ReflTransGen (SameThird G) x y) : C x = C y := by
  induction chain with
  | refl => rfl
  | tail _ pair ih => exact ih.trans (same_colour G C pair)

def Obstruction : Prop := ∃ x y, G.Adj x y ∧ Relation.ReflTransGen (SameThird G) x y

theorem not_three_colourable (obstruction : Obstruction G) : ¬ G.Colorable 3 := by
  rintro ⟨C⟩
  obtain ⟨x,y,edge,chain⟩ := obstruction
  exact C.valid edge (propagated_colour G C chain)

variable {E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem V E} {n : ℕ} {hubs : Fin n → V}

/-- Every untouched exterior inherits a complete three-colouring from an
Eulerian joint output. This is a necessary condition on geometric supply. -/
theorem outside_colourable (out : Output R hubs) (cancel : out.Cancel)
    (allowed : Set V) (inside : ∀ i, hubs i ∈ allowed) :
    ((rotationPrimalGraph R).induce allowedᶜ).Colorable 3 := by
  have even : EvenDegrees out.rotation := by
    intro x
    apply Nat.even_iff.mpr
    rw [out.parity]
    exact cancel (out.retained x).val (out.retained x).property
  obtain ⟨C⟩ := EulerianColouring.three_colourable out.rotation out.geometry even
  let keep (x : ↥allowedᶜ) : ↥(Kept hubs) := ⟨x.val,fun i same =>
    x.property (same.symm ▸ inside i)⟩
  exact ⟨.mk (fun x => C (out.retained.symm (keep x)))
    (fun edge => C.valid (out.preserved _ _ edge))⟩

/-- The obstruction excludes every compatible filling supported in the
allowed region, not merely the fillings tried by an algorithm. -/
theorem excludes_cancellation (out : Output R hubs) (allowed : Set V)
    (inside : ∀ i, hubs i ∈ allowed)
    (obstruction : Obstruction ((rotationPrimalGraph R).induce allowedᶜ)) :
    ¬ out.Cancel := fun cancel => not_three_colourable _ obstruction
      (outside_colourable out cancel allowed inside)

end
end FourColor.TriangleColourPropagation
