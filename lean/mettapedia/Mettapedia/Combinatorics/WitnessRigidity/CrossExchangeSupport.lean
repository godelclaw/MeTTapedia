import Mettapedia.Combinatorics.WitnessRigidity.CrossExchangeMultiplier

/-!
# The support of a primitive presentation is intrinsic

Common units in a polynomial ring over a field cannot translate
exponents. Thus arbitrary ring maps between polynomial rings over
fields preserve support equality between the two presentations.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossExchange
open Finset Matrix MvPolynomial PrimitiveRows WideMinors ReachableRows TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable {τ : Type*} [Field K] {A B : Table r J (Poly σ K)}

theorem unit {d : Poly σ K} (h : IsUnit d) (p : Poly σ K) :
    (d * p).support = p.support := by
  have empty : d.vars = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e mem
    exact one_ne_zero (fixed_zero mem (show d ∣ 1 from h.dvd) (map_one _))
  have eq := vars_eq_empty_iff_eq_C.mp empty
  have ne : d.coeff 0 ≠ 0 := by
    intro z
    apply h.ne_zero
    rw [eq,z,map_zero]
  ext l
  conv_lhs => rw [eq]
  rw [mem_support_iff,mem_support_iff,coeff_C_mul,mul_ne_zero_iff]
  exact and_iff_right ne

theorem equal [Fintype J] (φ : Poly σ K →+* Poly τ K) (sub : Within B A)
    (big : Large A) (large : Large B) (p : Primitive (minors A)) (q : Primitive (minors B))
    (j : Fin r → J) :
    (minors (B.map φ) j).support = (minors (A.map φ) j).support := by
  obtain ⟨d,hd⟩ := p.multiple (q := minors B) big (sub.cross big large)
  have h : IsUnit d := q d (fun i => ⟨_,hd i⟩)
  rw [← map_minors,← map_minors,hd,map_mul,unit (h.map φ)]

variable {s : Finset (Fin r)}

theorem same_constants (sub : Within B A) (big : Large A) (large : Large B) :
    constants B = constants A :=
  Submodule.ext (fun _ => (sub.same big large).symm)

theorem primitive (big : Large A) (sub : Within B A) (full : Large B)
    (dirs : Directions B) (fixed : ∀ i ∈ s, Constant (B i))
    (dim : WideMinors.count A = s.card) : Primitive (minors B) := by
  have f : Frame B s B := ⟨full,WideMinors.reflexive _,fun _ _ => rfl,fixed⟩
  apply Closed.primitive _ full f dirs
  apply maximal full f
  rw [← dim,WideMinors.count,WideMinors.count,same_constants sub big full]

end Mettapedia.Combinatorics.WitnessRigidity.CrossExchange
