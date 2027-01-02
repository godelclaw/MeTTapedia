import Mettapedia.Combinatorics.WitnessRigidity.CentralTraceTop

/-!
# The ordinary coefficient matrix as a block of the trace matrix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
open Finset Matrix PrefixRank BezoutWidth
open scoped Classical

variable {E F R : Type*} [CommRing R] {n a b s t i j : ℕ}

theorem homogeneous_append (g : Word E (i+j) → R) (u : Word E i) (v : Word E j) :
    homogeneous g (List.ofFn u ++ List.ofFn v) = g (Fin.append u v) := by
  rw [← list_append]
  exact congrFun (top_homogeneous g) (Fin.append u v)

theorem padded_cut {g : Word E (i+j) → R}
    (h : Through (PrefixRank.split (m := i) (q := j) g) s) :
    Through (face (homogeneous g) i j) s := by
  obtain ⟨L,G,e⟩ := h
  refine ⟨Matrix.of fun u p => if h : u.length = i then L (word u h) p else 0,
    Matrix.of fun p v => if h : v.length = j then G p (word v h) else 0,?_⟩
  ext u v
  by_cases a : u.length = i
  · by_cases b : v.length = j
    · have eq : homogeneous g (u ++ v) = g (Fin.append (word u a) (word v b)) := by
        simpa only [as_list] using homogeneous_append g (word u a) (word v b)
      simpa [face,eq,a,b,PrefixRank.split,Matrix.mul_apply] using
        congrArg (fun M => M (word u a) (word v b)) e
    · simp [face,homogeneous,Matrix.mul_apply,b]
      intro _ _ _
      omega
  · simp [face,homogeneous,Matrix.mul_apply,a]
    intro _ _ _
    omega

theorem ordinary_cut [Nonempty E] {g : Word E n → R}
    (h : Through (cut g i) s) (hij : i+j = n) :
    Through (face (homogeneous g) i j) s := by
  subst n
  let e := Classical.arbitrary E
  have eq : PrefixRank.split (m := i) (q := j) g =
      (cut g i).submatrix (fun u => Fin.append u (fun _ : Fin j => e))
        (fun v => Fin.append (fun _ : Fin i => e) v) := by
    ext x y
    simp [PrefixRank.split,cut,splice_append]
  apply padded_cut
  rw [eq]
  exact h.sub _ _

theorem trie [Fintype F] (f : Fin a → Word F (n+1) → R) : ∃ t, Layered f t := by
  induction n generalizing a with
  | zero => exact ⟨_,single f⟩
  | succ n ih =>
    let e := Fintype.equivFin (Fin a × F)
    let g (j) (y : Word F (n+1)) :=
      f (e.symm j).1 (PrefixRank.cons (e.symm j).2 y)
    obtain ⟨t,p⟩ := ih g
    refine ⟨a+t,.step (fun x => Matrix.of fun i j =>
      if e (i,x) = j then 1 else 0) p ?_⟩
    intro i x y
    simp [ite_mul,g]

theorem ordinary_exists [Fintype E] (g : Word E (n+1) → R) :
    ∃ t, Traces (n+1) (homogeneous g) t := by
  have h : Short (n+1) (homogeneous g) :=
    fun u hu => by simp [homogeneous,hu.ne']
  obtain ⟨t,p⟩ := trie (fun _ : Fin 1 => lift (n := n+1) (homogeneous g))
  exact ⟨t,_,p,section_lift h⟩

end Mettapedia.Combinatorics.WitnessRigidity.CentralTrace
