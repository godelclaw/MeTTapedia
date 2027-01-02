import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceCollect

/-!
# Independent inner-rank witnesses on arbitrary row and column sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

variable {I J : Type*}

theorem plus {A B : Matrix I J R} (ha : Through A s) (hb : Through B t) :
    Through (A+B) (s+t) := by
  obtain ⟨L,G,rfl⟩ := ha
  obtain ⟨P,Q,rfl⟩ := hb
  refine ⟨Matrix.of fun i => Fin.append (L i) (P i), Matrix.of (Fin.append (fun i j => G i j) (fun i j => Q i j)),?_⟩
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_add]
  simp only [of_apply,Fin.append_left,Fin.append_right]

theorem restrict {A : Matrix I J R} (h : Through A s) (p : I → Prop) (q : J → Prop)
    [DecidablePred p] [DecidablePred q] :
    Through (Matrix.of fun i j => if p i ∧ q j then A i j else 0) s := by
  obtain ⟨L,G,rfl⟩ := h
  refine ⟨Matrix.of fun i j => if p i then L i j else 0,
    Matrix.of fun i j => if q j then G i j else 0,?_⟩
  ext i j
  by_cases pi : p i <;> by_cases qj : q j <;> simp [pi,qj,Matrix.mul_apply]

theorem empty_rows (f : Fin a → List E → R) :
    Through (Matrix.of fun p : Fin a × List E => fun v =>
      if p.2 = [] then f p.1 v else 0) a := by
  refine ⟨Matrix.of fun p i => if p.2 = [] ∧ i = p.1 then 1 else 0,
    Matrix.of f,?_⟩
  ext ⟨i,u⟩ v
  by_cases h : u = [] <;> simp [h,Matrix.mul_apply,ite_mul]

def hankel (f : Fin a → List E → R) : Matrix (Fin a × List E) (List E) R :=
  Matrix.of fun p v => f p.1 (p.2 ++ v)

theorem sink :
    Through (hankel (a := 1) (E := E) (R := R)
      (fun _ => collect (n := 0) (fun _ => 1))) 1 := by
  let f : Fin 1 → List E → R := fun _ => collect (n := 0) (fun _ => 1)
  have e : hankel f = Matrix.of (fun p : Fin 1 × List E => fun v =>
      if p.2 = [] then f p.1 v else 0) := by
    ext p v
    by_cases h : p.2 = [] <;> simp [h,hankel,f,collect]
  exact e.symm ▸ empty_rows f

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
