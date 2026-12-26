import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceOrdinary

/-!
# Failure of the reverse estimate over a fixed integral domain

Two ordinary letters with a third, central, letter have commutation
graph the three-vertex path. Projecting the central letter to zero
recovers the product on the endpoints.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

theorem transfer [Fintype E] [Nonempty E] {g : Word E n → R}
    (hn : 0 < n) (tests : Tests g 1) (exactWidth : CutGap.Exact g s) :
    (∃ t, Traces n (homogeneous g) t) ∧
    (∀ i ≤ n, Through (face (homogeneous g) i (n-i)) 1) ∧
    (∀ t, Traces n (homogeneous g) t → s ≤ t) := by
  refine ⟨?_,fun i hi => ordinary_cut (tests i hi) (Nat.add_sub_of_le hi),
    fun t p => exactWidth.2 t (projected_bound p)⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ordinary_exists g

theorem path (K : Type*) [Field K] (h : ℕ) (hh : 0 < h) :
    let R := CutGap.base K (CutGap.Symbols K Bool)
    IsDomain R ∧
    ∃ f : List Bool → R, (∃ t, Traces (4*h) f t) ∧
      (∀ i ≤ 4*h, Through (face f i (4*h-i)) 1) ∧
      ∀ t, Traces (4*h) f t → 2^h ≤ t := by
  obtain ⟨cuts,exactWidth⟩ := CutGap.binary (K := K) Fin.valEmbedding hh rfl
  exact ⟨CutGap.domain K Bool,_,transfer (by omega) cuts exactWidth⟩

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
