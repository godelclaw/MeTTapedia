import Mettapedia.Combinatorics.WitnessRigidity.PrefixRankExact

/-!
# Exact and border widths for words

When evaluation has a section on constants, the converse to
specialization is given by the constant family. The polynomial
parameter case uses rational functions for the layers.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
open Matrix Finset
open scoped Classical

variable {E K : Type*} {n m q w : ℕ}
variable {R L : Type*} [CommRing R] [Field L] [Field K] {f : Word E n → K}

theorem run_map (φ : K →+* L) (M : Layers E K n w) (x : Word E n) :
    (run M x).map φ = run (fun i a => (M i a).map φ) x := by
  rw [← RingHom.mapMatrix_apply]
  simp only [run,map_list_prod,List.map_ofFn,Function.comp_def,RingHom.mapMatrix_apply]

theorem Realizes.map (h : Realizes f w) (φ : K →+* L) : Realizes (φ ∘ f) w := by
  obtain ⟨M,i,j,ok⟩ := h
  refine ⟨fun k a => (M k a).map φ,i,j,fun x => ?_⟩
  rw [← run_map,Matrix.map_apply,Function.comp_apply,ok]

theorem Realizes.limit (h : Realizes f w) (i : R →+* L) (v : R →+* K)
    (j : K →+* R) (sec : Function.LeftInverse v j) : Limit R L i v f w :=
  ⟨j ∘ f,fun x => sec (f x),h.map (i.comp j)⟩

/-- Output entries are polynomial in the parameter. Individual layers
are rational functions and may have poles at zero. -/
def Border (f : Word E n → K) (w : ℕ) :=
  Limit (Polynomial K) (RatFunc K) (algebraMap (Polynomial K) (RatFunc K))
    (Polynomial.evalRingHom 0) f w

theorem Realizes.border (h : Realizes f w) : Border f w :=
  h.limit _ _ Polynomial.C (fun _ => Polynomial.eval_C)

variable [Fintype E] [Nonempty E]

theorem Border.bounded (h : Border f w) : Bounded f w :=
  Limit.bounded (IsFractionRing.injective _ (RatFunc K)) h

theorem limit_iff (len : 0 < n) (pos : 0 < w) (i : R →+* L) (v : R →+* K)
    (inj : Function.Injective i) (j : K →+* R) (sec : Function.LeftInverse v j) :
    Limit R L i v f w ↔ Realizes f w :=
  ⟨Limit.exact len pos inj, fun h => h.limit i v j sec⟩

theorem border_iff (len : 0 < n) (pos : 0 < w) (f : Word E n → K) :
    Border f w ↔ Bounded f w :=
  ⟨Border.bounded, fun h => (h.realizes len pos).border⟩

end Mettapedia.Combinatorics.WitnessRigidity.PrefixRank
