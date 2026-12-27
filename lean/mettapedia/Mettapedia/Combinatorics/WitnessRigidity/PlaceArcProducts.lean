import Mettapedia.Combinatorics.WitnessRigidity.PlaceArcPoint

/-!
# A single valuation realizes every polynomial border point of edge products
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
open Finset Equiv EdgeRank MvPolynomial IsLocalRing
open scoped Classical

variable {K F R I J V T : Type*} [Field K] [Field F] [CommRing R]

variable [Fintype V] [Fintype T]

abbrev Parameter (T V : Type*) := T ⊕ (T × V × V)

noncomputable def coordinates (K T : Type*) [Field K] [Fintype T] (p : Perm V) :
    MvPolynomial (Parameter T V) K :=
  ∑ i : T, X (Sum.inl i) * ∏ j : V, X (Sum.inr (i,j,p j))

theorem image (a : Parameter T V → K) :
    Expansion (fun p => eval a (coordinates K T p)) (fun i j k => a (.inr (i,j,k)))
      (fun i => a (.inl i)) := by
  intro p
  simp [coordinates,product]

abbrev Generic (K T V : Type*) [Field K] :=
  FractionRing (MvPolynomial (Parameter T V) K)

/-- Coefficients and summands may have poles. Only the sum is integral. -/
theorem witness {y : Perm V → K} (h : Border T y) :
    ∃ (B : ValuationSubring (Generic K T V)) (φ : K →+* ResidueField B) (c : Perm V → B)
      (u : T → V → V → Generic K T V) (b : T → Generic K T V),
      Expansion (B.subtype ∘ c) u b ∧ ∀ i, residue B (c i) = φ (y i) := by
  let g := algebraMap (MvPolynomial (Parameter T V) K) (Generic K T V)
  obtain ⟨B,φ,c,hc,k⟩ := polynomial (coordinates K T) y
    (fun q hq => h q fun z u b e => by
      let a := Sum.elim b (fun x : T × V × V => u x.1 x.2.1 x.2.2)
      have eq := image a
      have uniq := funext (fun p => (e p).trans (eq p).symm)
      rw [uniq]
      exact hq a) g (IsFractionRing.injective _ _)
  refine ⟨B,φ,c,fun i j k => g (X (.inr (i,j,k))),fun i => g (X (.inl i)),?_,k⟩
  intro p
  rw [Function.comp_apply,hc]
  simp [coordinates,product]

end Mettapedia.Combinatorics.WitnessRigidity.PlaceArc
