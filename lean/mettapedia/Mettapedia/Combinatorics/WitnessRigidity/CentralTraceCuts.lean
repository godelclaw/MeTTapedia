import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceLift

/-!
# The rank cost of the canonical lift

On the ordinary side of the boundary, a canonical word gives
one entry of the trace matrix. Once the central letter has been
seen, the only possible suffix consists of central letters.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

def face (f : List E → R) (i j : ℕ) : Matrix (List E) (List E) R :=
  Matrix.of fun u v => if u.length ≤ i ∧ v.length ≤ j then f (u ++ v) else 0

theorem lower {f : List E → R} (p : Traces n f s) (i j : ℕ) :
    Through (face f i j) s := restrict (full p) (fun u => u.length ≤ i) (fun v => v.length ≤ j)

noncomputable def before (f : List E → R) (i j : ℕ) :
    Matrix (Word (Option E) i) (Word (Option E) j) R :=
  Matrix.of fun x y =>
    if none ∈ List.ofFn x then 0 else
      (parse (List.ofFn y)).elim 0 (fun v => f (strip (List.ofFn x) ++ v))

noncomputable def earlier (f : List E → R) (x : Word (Option E) i) :=
  if none ∈ List.ofFn x then lift f x else 0

noncomputable def empty (R : Type*) [CommRing R] (y : Word (Option E) j) : R :=
  if blank (List.ofFn y) then 1 else 0

theorem list_append (x : Word F i) (y : Word F j) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  have e (k : Fin i) : Fin.castLE (Nat.le_add_right i j) k = Fin.castAdd j k := rfl
  simp only [e,Fin.append_left,Fin.append_right]

theorem decompose (f : List E → R) :
    PrefixRank.split (m := i) (q := j) (lift f) =
      before f i j + Matrix.of fun x y => earlier f x * empty R y := by
  ext x y
  simp only [PrefixRank.split,of_apply,Matrix.add_apply,earlier,empty,before,lift,list_append]
  by_cases h : none ∈ List.ofFn x
  · rw [parse_after _ _ h]
    by_cases v : blank (List.ofFn y) <;> simp [h,v]
  · rw [parse_before _ _ h]
    cases parse (List.ofFn y) <;> simp [h]

theorem before_bound {f : List E → R} (test : Through (face f i j) t) :
    Through (before f i j) t := by
  obtain ⟨L,G,e⟩ := test
  refine ⟨Matrix.of fun x k => if none ∈ List.ofFn x then 0 else L (strip (List.ofFn x)) k,
    Matrix.of fun k y => (parse (List.ofFn y)).elim 0 (G k),?_⟩
  ext x y
  by_cases h : none ∈ List.ofFn x
  · simp [Matrix.mul_apply,before,h,-List.mem_ofFn]
  cases p : parse (List.ofFn y) with
  | none => simp [Matrix.mul_apply,before,h,-List.mem_ofFn,p]
  | some v =>
    have hv : v.length ≤ j := by simpa using parse_length p
    have hu : (strip (List.ofFn x)).length ≤ i := by
      exact (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    simpa [face,hu,hv,Matrix.mul_apply,before,h,-List.mem_ofFn,p] using
      congrArg (fun M => M (strip (List.ofFn x)) v) e

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
