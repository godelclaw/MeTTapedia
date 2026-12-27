import Mettapedia.Combinatorics.WitnessRigidity.WideMinorsPivot
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Row tests, scalar extension and ratios of Plücker coordinates

The polynomial tests describe exactly the span over the fraction
field when one maximal minor is nonzero.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WideMinors
open Finset Matrix MvPolynomial
open scoped Classical

variable {r : ℕ} {σ K R S I J : Type*}

open PrimitiveRows

variable [CommRing R] {A B : Table r J R} {v : J → R}

theorem map_minors [CommRing S] (f : R →+* S) (A : Table r J R) (c : Fin r → J) :
    f (minors A c) = minors (A.map f) c := by
  rw [minors, RingHom.map_det,RingHom.mapMatrix_apply,minors,submatrix_map]

theorem member_map [CommRing S] {f : R →+* S} (inj : Function.Injective f) :
    Member (A.map f) (f ∘ v) ↔ Member A v := by
  unfold Member
  apply forall_congr'
  intro c
  rw [← inj.eq_iff (a := (v ∘ c) ⬝ᵥ cof (A.submatrix id c)) (b := 0)]
  simp only [dotProduct,Function.comp_apply,map_zero,map_sum,map_mul,map_cof,submatrix_map]

theorem Member.linear [IsDomain R] {d : R} {c : Fin r → R} (hd : d ≠ 0)
    (e : ∑ i, c i • A i = d • v) : Member A v := by
  intro j
  have eq := congrArg (fun w : J → R => (w ∘ j) ⬝ᵥ cof (A.submatrix id j)) e
  have lhs : (∑ i, c i • A i) ∘ j = ∑ i, c i • (A.submatrix id j) i := by
    funext l
    simp
  have rhs : (d • v) ∘ j = d • (v ∘ j) := rfl
  change ((∑ i, c i • A i) ∘ j) ⬝ᵥ _ = ((d • v) ∘ j) ⬝ᵥ _ at eq
  rw [lhs,rhs,sum_dotProduct] at eq
  simp only [smul_dotProduct, annihilates, mul_zero, sum_const_zero,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left hd

theorem member_span [Field K] {M : Table r J K} {x : J → K} (big : Large M) :
    Member M x ↔ x ∈ Submodule.span K (Set.range (fun i => M i)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := big
    refine ⟨fun i => (minors M j)⁻¹ * minors (M.updateRow i x) j,?_⟩
    change ∑ i, _ • M i = x
    simp only [mul_smul,← Finset.smul_sum,h.expand,inv_smul_smul₀ hj]
  · rintro ⟨c,hc⟩
    exact Member.linear (c := c) one_ne_zero (by rw [one_smul]; exact hc)

theorem member_field [IsDomain R] (F : Type*) [Field F] [Algebra R F]
    [IsFractionRing R F] (big : Large A) :
    Member A v ↔ (algebraMap R F ∘ v) ∈
      Submodule.span F (Set.range (fun i => (A.map (algebraMap R F)) i)) := by
  have inj := IsFractionRing.injective R F
  rw [← member_map (v := v) (A := A) inj, member_span]
  obtain ⟨j,hj⟩ := big
  exact ⟨j,by rw [← map_minors,← map_zero (algebraMap R F),inj.ne_iff]; exact hj⟩

theorem Within.same [IsDomain R] (h : Within B A) (ha : Large A) (hb : Large B) :
    Member A v ↔ Member B v := by
  obtain ⟨d,e,hd,he,eq⟩ := h.ratio ha hb
  have prop (u : Fin (r+1) → J) :
      d • cof (A.submatrix id u) = e • cof (B.submatrix id u) := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,read]
    rw [mul_left_comm,eq,mul_left_comm]
  unfold Member
  apply forall_congr'
  intro u
  have rel := congrArg (fun w => (v ∘ u) ⬝ᵥ w) (prop u)
  simp only [dotProduct_smul, smul_eq_mul] at rel
  rw [← mul_eq_zero_iff_left hd,rel,mul_eq_zero_iff_left he]

theorem Within.cross [IsDomain R] (h : Within B A) (ha : Large A) (hb : Large B)
    (i j : Fin r → J) :
    minors B i * minors A j = minors B j * minors A i := by
  obtain ⟨d,e,_,he,eq⟩ := h.ratio ha hb
  apply mul_left_cancel₀ he
  rw [← mul_assoc,← eq,← mul_assoc,← eq,mul_right_comm]

end Mettapedia.Combinatorics.WitnessRigidity.WideMinors
