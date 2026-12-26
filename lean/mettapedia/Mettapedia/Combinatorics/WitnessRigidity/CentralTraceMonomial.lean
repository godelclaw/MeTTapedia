import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceBounds

/-!
# A path with one vertex at each level

A monomial with ordinary word u and k copies of the central
letter has a program with exactly length u + k + 1 vertices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

noncomputable def atom (R : Type*) [CommRing R] (u : List E) (v : List E) : R :=
  if v = u then 1 else 0

noncomputable def place (x : F) (g : Word F n → R) (y : Word F (n+1)) :=
  if y 0 = x then g (Fin.tail y) else 0

theorem piece (x y : F) (g : Word F n → R) :
    place x g ∘ PrefixRank.cons y = if y = x then g else fun _ => 0 := by
  funext v
  by_cases h : y = x <;> simp [h,place,PrefixRank.cons]

theorem prepend {g : Word F n → R} (p : Produces g s) (x : F) :
    Produces (place x g) (s+1) := by
  rw [add_comm s 1]
  refine Layered.step (fun a => Matrix.of fun _ _ => if a = x then 1 else 0) p ?_
  intro i a y
  by_cases h : a = x <;> simp [place,PrefixRank.cons,h]

theorem central {f : List E → R} (p : Traces n f s) :
    Traces (n+1) f (s+1) := by
  obtain ⟨g,hg,rfl⟩ := p
  refine ⟨_,prepend hg none,?_⟩
  funext u
  cases u <;> simp only [collect,piece,ite_true,Option.some_ne_none,ite_false,
    collect_zero,add_zero]

theorem ordinary {u : List E} (p : Traces n (atom R u) s) (x : E) :
    Traces (n+1) (atom R (x::u)) (s+1) := by
  obtain ⟨g,hg,e⟩ := p
  refine ⟨_,prepend hg (some x),?_⟩
  funext v
  cases v with
  | nil => simp [collect,piece,collect_zero,atom]
  | cons a v =>
    by_cases h : a = x
    · subst a
      simp [collect,piece,collect_zero,e,atom]
    · simp [collect,piece,h,collect_zero,atom]

theorem monomial (u : List E) (k : ℕ) :
    Traces (u.length+k) (atom R u) (u.length+k+1) := by
  induction u with
  | nil =>
    simp only [List.length_nil,zero_add]
    induction k with
    | zero => exact ⟨fun _ => 1,.stop,by funext u; simp [collect,atom]⟩
    | succ k ih => exact central ih
  | cons x u ih =>
    rw [List.length_cons,show u.length+1+k = u.length+k+1 by omega]
    exact ordinary ih x

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
