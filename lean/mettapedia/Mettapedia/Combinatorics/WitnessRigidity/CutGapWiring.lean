import Mettapedia.Combinatorics.WitnessRigidity.CutGapLower

/-!
# Gluing products at a state

Intermediate changes of basis and reset matrices can be absorbed
into a neighbouring layer. We only require a nonempty interval
on the side receiving the extra matrix.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CutGap
open Finset Matrix PrefixRank
open scoped Classical

variable {K R A U V W : Type*} [Field K] [CommRing R] [Algebra K R]
variable [AddCommGroup A] [Module K A] {w : ℕ}

variable {E : Type*} {n m h : ℕ}

abbrev Sq (R : Type*) (w : ℕ) := Matrix (Fin w) (Fin w) R

theorem left (M : Layers E R n w) (hn : 0 < n) (B : Sq R w) :
    ∃ L : Layers E R n w, ∀ x, run L x = B * run M x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨Fin.cases (fun a => B * M 0 a) (fun i => M i.succ),?_⟩
  intro x
  simp only [run,List.ofFn_succ,List.prod_cons,Fin.cases_zero,Fin.cases_succ,Matrix.mul_assoc]

theorem right (M : Layers E R n w) (hn : 0 < n) (B : Sq R w) :
    ∃ L : Layers E R n w, ∀ x, run L x = run M x * B := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨Fin.lastCases (fun a => M (Fin.last k) a * B) (fun i => M i.castSucc),?_⟩
  intro x
  simp only [run,List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
    Fin.lastCases_last,Fin.lastCases_castSucc,Matrix.mul_assoc]

theorem joined (M : Layers E R n w) (N : Layers E R m w) (x : Word E n) (y : Word E m) :
    run (Fin.append M N) (Fin.append x y) = run M x * run N y := by
  rw [run_append]
  simp only [Fin.append_left,Fin.append_right]

theorem block (f : Word E (n+m) → R) (M : Layers E R (n+m) w) (i j : Fin w)
    (ok : ∀ (x : Word E n) (y : Word E m), f (Fin.append x y) = run M (Fin.append x y) i j) :
    Realizes f w := by
  refine ⟨M,i,j,fun z => ?_⟩
  simpa only [Fin.append_castAdd_natAdd] using
    ok (fun p => z (Fin.castAdd m p)) (fun p => z (Fin.natAdd n p))

def reset (j k : Fin w) : Sq R w := Matrix.of fun p q =>
  if p = j then if q = k then 1 else 0 else 0

theorem reset_mul (M N : Sq R w) (i j k l : Fin w) :
    (M * (reset (R := R) j k * N)) i l = M i j * N k l := by
  rw [Matrix.mul_apply,sum_eq_single j]
  · simp [Matrix.mul_apply,reset,ite_mul]
  · intro p _ hp
    simp [Matrix.mul_apply,reset,hp]
  · simp

theorem multiply {f : Word E n → R} {g : Word E m → R}
    (hf : Realizes f w) (hg : Realizes g w) (hm : 0 < m)
    {t : Word E (n+m) → R}
    (eq : ∀ x y, t (Fin.append x y) = f x * g y) : Realizes t w := by
  obtain ⟨M,i,j,mx⟩ := hf
  obtain ⟨N,k,l,ny⟩ := hg
  obtain ⟨P,hP⟩ := left N hm (reset j k)
  apply block (n := n) (m := m) t (Fin.append M P) i l
  intro x y
  rw [eq,mx,ny,joined,hP,reset_mul]

end Mettapedia.Combinatorics.WitnessRigidity.CutGap
