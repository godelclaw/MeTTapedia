import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankDegree
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Regular outputs with unbounded layer degrees

The witness for a border computation is a single polynomial over a
ring of regular parameters. It need only admit a product representation
over the ambient field. Both the layer degree and the output degree
before specialization are existentially quantified.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical
open MvPolynomial

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Field L]
  {n D w : ℕ}

theorem inBox_exists (f : MvPolynomial (Fin n) R) : ∃ D, InBox D f := by
  refine ⟨f.support.sup (fun t => univ.sup (fun i => t i)), ?_⟩
  intro t ht i
  exact le_trans (le_sup (s := univ) (f := fun i => t i) (mem_univ i))
    (le_sup (f := fun t : Fin n →₀ ℕ => univ.sup fun i => t i) (mem_support_iff.mpr ht))

theorem InBox.map {f : MvPolynomial (Fin n) R} (small : InBox D f) (φ : R →+* S) :
    InBox D (MvPolynomial.map φ f) := by
  intro t nz
  apply small
  intro e
  exact nz (by rw [coeff_map,e,map_zero])

theorem table_map (D : ℕ) (f : MvPolynomial (Fin n) R) (φ : R →+* S) :
    table D (MvPolynomial.map φ f) = φ ∘ table D f := by
  funext x
  exact coeff_map φ f _

theorem AnyDegree.map {f : MvPolynomial (Fin n) K} (h : AnyDegree f w) (φ : K →+* L) :
    AnyDegree (MvPolynomial.map φ f) w := by
  obtain ⟨d,r⟩ := h
  obtain ⟨small,program⟩ := (product_iff _ _).mp r
  rw [any_iff (small.map φ),table_map]
  exact program.map φ

def RegularOutput (i : R →+* L) (v : R →+* K) (f : MvPolynomial (Fin n) K) (w : ℕ) :=
  ∃ g : MvPolynomial (Fin n) R, MvPolynomial.map v g = f ∧ AnyDegree (MvPolynomial.map i g) w

variable {i : R →+* L} {v : R →+* K} {f : MvPolynomial (Fin n) K}

theorem RegularOutput.exact (len : 0 < n) (pos : 0 < w)
    (inj : Function.Injective i) (h : RegularOutput i v f w) : AnyDegree f w := by
  obtain ⟨g,rfl,ok⟩ := h
  obtain ⟨d,small⟩ := inBox_exists g
  rw [any_iff (small.map v),table_map]
  rw [any_iff (small.map i),table_map] at ok
  have limit : Limit R L i v (v ∘ table d g) w := ⟨_,fun _ => rfl,ok⟩
  exact limit.exact len pos inj

theorem AnyDegree.regular (h : AnyDegree f w) (i : R →+* L) (v : R →+* K)
    (j : K →+* R) (sec : Function.LeftInverse v j) : RegularOutput i v f w := by
  refine ⟨MvPolynomial.map j f, ?_, ?_⟩
  · ext t
    rw [coeff_map,coeff_map,sec _]
  · rw [MvPolynomial.map_map]
    exact h.map _

theorem regular_iff (len : 0 < n) (pos : 0 < w)
    (inj : Function.Injective i) (j : K →+* R) (sec : Function.LeftInverse v j) :
    RegularOutput i v f w ↔ AnyDegree f w :=
  ⟨RegularOutput.exact len pos inj,fun h => h.regular i v j sec⟩

def PolynomialBorder (f : MvPolynomial (Fin n) K) (w : ℕ) :=
  RegularOutput (algebraMap (Polynomial K) (RatFunc K)) (Polynomial.evalRingHom 0) f w

theorem polynomialBorder_iff (len : 0 < n) (pos : 0 < w) (small : InBox D f) :
    PolynomialBorder f w ↔ Bounded (table D f) w := by
  rw [PolynomialBorder, regular_iff len pos (IsFractionRing.injective _ (RatFunc K))
    Polynomial.C (fun _ => Polynomial.eval_C), any_iff small, realizes_iff len pos]

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
