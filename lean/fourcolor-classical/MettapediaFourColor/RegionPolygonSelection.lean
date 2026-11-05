import MettapediaFourColor.PolygonColourNormalForm

/-!
# Polygon selection preserves a prescribed exterior witness

A supplied four-colouring may use its fourth colour only inside a chosen
region. Saturation and every subsequent hole filling retain all exterior
colours. Thus a geometric extension across a corridor or a junction can
be consumed directly, with no independent reselection at its boundary.
-/
namespace FourColor.RegionPolygonSelection
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip PolygonHoleBatch
open GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{u,v,w} V E) (geometry : Geometry R)
  (short : ∀ x, degree R x = 5 ∨ degree R x = 6)
  (simple : ∀ x, SimpleAt R x)

include short simple in
/-- The region controls where holes may occur, and the output carries the
literal original colours on every exterior vertex. -/
theorem supplied (C : (rotationPrimalGraph R).Coloring (Fin 4))
    (region : Set V) (outside : ∀ x, x ∉ region → C x ≠ 3) :
    ∃ (n : ℕ) (hubs : Fin n → V) (admitted : Admissible R hubs)
      (p : Program R geometry hubs), p.output.Cancel ∧
      (∀ i, hubs i ∈ region) ∧
      ∃ D : (rotationPrimalGraph p.output.rotation).Coloring (Fin 3),
        ∀ x, (p.output.retained x).val ∉ region →
          (D x).castSucc = C (p.output.retained x).val := by
  obtain ⟨F,saturated,original⟩ :=
    SaturatedFourthColouring.exists_saturated_preserving _ C
  let I := {x : V // F x = 3}
  let n := Fintype.card I
  let index : Fin n ≃ I := (Fintype.equivFin I).symm
  let hubs : Fin n → V := fun i => (index i).val
  have injective : Function.Injective hubs := fun i j same => index.injective (Subtype.ext same)
  have fourth : ∀ i, F (hubs i) = 3 := fun i => (index i).property
  have covered : ∀ x, F x = 3 → ∃ i, hubs i = x := by
    intro x hx
    obtain ⟨i,hi⟩ := index.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have admitted : Admissible R hubs := {
    injective := injective
    independent := fun i j edge => F.valid edge ((fourth i).trans (fourth j).symm)
    simple := fun i => simple (hubs i)
    large := fun i => by rcases short (hubs i) with h | h <;> omega }
  obtain ⟨p,D,agree⟩ := ColouredHoleBatch.joint_choice R geometry F hubs admitted
    (fun i => short (hubs i)) fourth (fun i => saturated (hubs i) (fourth i))
  have absent : ∀ y : p.output.Vertex, D y ≠ 3 := by
    intro y same
    rw [agree] at same
    obtain ⟨i,hit⟩ := covered (p.output.retained y).val same
    exact (p.output.retained y).property i hit.symm
  let three := SaturatedFourthColouring.lower _ D absent
  have even := ThreeColourEvenDegrees.even p.output.rotation p.output.geometry three
  refine ⟨n,hubs,admitted,p,?_,?_,three,?_⟩
  · intro x kept
    let y := p.output.retained.symm ⟨x,kept⟩
    have zero := Nat.even_iff.mp (even y)
    rw [p.output.parity] at zero
    simpa only [y,Equiv.apply_symm_apply] using zero
  · intro i
    by_contra missing
    have keep := original (hubs i) (outside (hubs i) missing)
    exact outside (hubs i) missing (keep.symm.trans (fourth i))
  · intro x external
    have lower : (three x).castSucc = D x := by apply Fin.ext; rfl
    rw [lower,agree]
    exact original _ (outside _ external)

end
end FourColor.RegionPolygonSelection
