import MettapediaFourColor.ColouredHoleBatch

/-!
# Polygonal-hole normal form of a supplied four-colouring

On a simple five/six sphere, an existing proper four-colouring supplies
an independent polygonal-hole reduction to an even sphere. This converse
describes exactly the strength of unrestricted joint selection. It does
not supply a colouring of an arbitrary input; geometric consumers must
provide their initial witness independently of the completed theorem.
-/
namespace FourColor.PolygonColourNormalForm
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
/-- The geometric output uses actual ear programs and one shared witness. -/
theorem supplied (coloured : (rotationPrimalGraph R).Colorable 4) :
    ∃ (n : ℕ) (hubs : Fin n → V) (admitted : Admissible R hubs)
      (p : Program R geometry hubs), p.output.Cancel := by
  obtain ⟨C⟩ := coloured
  obtain ⟨C,saturated⟩ := SaturatedFourthColouring.exists_saturated _ C
  let I := {x : V // C x = 3}
  let n := Fintype.card I
  let index : Fin n ≃ I := (Fintype.equivFin I).symm
  let hubs : Fin n → V := fun i => (index i).val
  have injective : Function.Injective hubs := fun i j same => index.injective (Subtype.ext same)
  have fourth : ∀ i, C (hubs i) = 3 := fun i => (index i).property
  have supplied : ∀ x, C x = 3 → ∃ i, hubs i = x := by
    intro x hx
    obtain ⟨i,hi⟩ := index.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have admitted : Admissible R hubs := {
    injective := injective
    independent := fun i j edge => C.valid edge ((fourth i).trans (fourth j).symm)
    simple := fun i => simple (hubs i)
    large := fun i => by rcases short (hubs i) with h | h <;> omega }
  obtain ⟨p,D,agree⟩ := ColouredHoleBatch.joint_choice R geometry C hubs admitted
    (fun i => short (hubs i)) fourth (fun i => saturated (hubs i) (fourth i))
  have absent : ∀ y : p.output.Vertex, D y ≠ 3 := by
    intro y same
    rw [agree] at same
    obtain ⟨i,hit⟩ := supplied (p.output.retained y).val same
    exact (p.output.retained y).property i hit.symm
  let three := SaturatedFourthColouring.lower _ D absent
  have even := ThreeColourEvenDegrees.even p.output.rotation p.output.geometry three
  refine ⟨n,hubs,admitted,p,?_⟩
  intro x kept
  let y := p.output.retained.symm ⟨x,kept⟩
  have zero := Nat.even_iff.mp (even y)
  rw [p.output.parity] at zero
  simpa only [y,Equiv.apply_symm_apply] using zero

include short simple in
/-- Unrestricted joint parity selection is a normal form of colourability,
not a weaker existence assertion that counting alone has established. -/
theorem colourable_iff :
    (rotationPrimalGraph R).Colorable 4 ↔
      ∃ (n : ℕ) (hubs : Fin n → V) (admitted : Admissible R hubs)
        (p : Program R geometry hubs), p.output.Cancel := by
  constructor
  · exact supplied R geometry short simple
  · rintro ⟨n,hubs,admitted,p,cancel⟩
    exact p.output.four_colourable admitted cancel

include geometry in
theorem nonempty_of_odd {n : ℕ} {hubs : Fin n → V} (p : Program R geometry hubs)
    (cancel : p.output.Cancel) (odd : ∃ x, ¬ Even (degree R x)) : 0 < n := by
  by_contra empty
  have zero : n = 0 := by omega
  subst n
  have initialEven : EvenDegrees R := by
    intro x
    apply Nat.even_iff.mpr
    have eq := cancel x (by intro i; exact Fin.elim0 i)
    simpa using eq
  obtain ⟨x,hx⟩ := odd
  exact hx (initialEven x)

end
end FourColor.PolygonColourNormalForm
