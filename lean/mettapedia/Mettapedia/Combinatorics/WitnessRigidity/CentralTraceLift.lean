import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceParser

/-!
# The canonical lift is a right inverse in the given degree
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

theorem list_cons (x : F) (y : Word F n) :
    List.ofFn (PrefixRank.cons x y) = x :: List.ofFn y := by
  simp [PrefixRank.cons,List.ofFn_succ]

theorem collect_zero (u : List E) : collect (fun _ : Word (Option E) n => (0 : R)) u = 0 := by
  induction n generalizing u with
  | zero => simp [collect]
  | succ n ih =>
    cases u <;> simp [collect,Function.comp_def,ih]

theorem only_blank (f : Word (Option E) n → R)
    (h : ∀ y, ¬blank (List.ofFn y) → f y = 0) (x : E) (u : List E) :
    collect f (x :: u) = 0 := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    have e : f ∘ PrefixRank.cons (some x) = fun _ => 0 :=
      funext fun y => h _ (by simp [PrefixRank.cons,blank])
    have t : ∀ y, ¬blank (List.ofFn y) → (f ∘ PrefixRank.cons none) y = 0 :=
      fun y ne => h _ (by simpa [PrefixRank.cons,blank] using ne)
    rw [collect,ih _ t]
    simp only [e,collect_zero,add_zero]

theorem lift_some (f : List E → R) (x : E) :
    (lift (n := n+1) f) ∘ PrefixRank.cons (some x) =
    lift (fun v => f (x::v)) := by
  funext y
  simp only [Function.comp_apply,lift,list_cons,parse]
  cases parse (List.ofFn y) <;> rfl

theorem lift_collect (f : List E → R) (u : List E) :
    collect (lift (n := n) f) u = if u.length ≤ n then f u else 0 := by
  induction n generalizing u f with
  | zero => cases u <;> simp [collect,lift,parse]
  | succ n ih =>
    cases u with
    | nil =>
      have h : blank (List.ofFn (fun _ : Fin (n+1) => (none : Option E))) := by
        simp [blank]
      rw [collect_empty,lift,parse_blank h]
      simp
    | cons x v =>
      have h : ∀ y, ¬blank (List.ofFn y) →
          (lift (n := n+1) f ∘ PrefixRank.cons none) y = 0 := by
        intro y ne
        simp only [Function.comp_apply,lift,list_cons,parse,ite_eq_right_iff.mpr (fun x => (ne x).elim),Option.elim_none]
      rw [collect,only_blank _ h]
      simp only [zero_add,lift_some,ih,List.length_cons,Nat.succ_le_succ_iff]

theorem section_lift {f : List E → R} (h : Short n f) : collect (lift (n := n) f) = f := by
  funext u
  rw [lift_collect]
  split
  · rfl
  · exact (h u (by omega)).symm

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
