import Mettapedia.Combinatorics.WitnessRigidity.GaussianTermCircle

/-!
# Three planes incident with a distinguished coordinate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
open AddMonoidAlgebra Complex PhaseChoice GaussianTerm Finset
open scoped Classical

abbrev Idx := Fin 3
abbrev Row := Idx → Term

structure Frame where
  C : P
  A : Idx → P
  D : ℤ
  d : Idx → ℤ
  center : Shape C D
  side : ∀ i, Shape (A i) (d i)
  high : ∀ i, d i ≤ D

def Frame.Solves (F : Frame) (y : Row) :=
  F.C + ∑ i, F.A i * (y i).pol = 0

def Frame.Distinct (F : Frame) :=
  Function.Injective F.A ∧ ∀ i, F.A i ≠ F.C

def Tri (i j k : Idx) := i ≠ j ∧ j ≠ k ∧ k ≠ i

def Hits (y : Row) (i : Idx) := y i = -1
def Miss (y : Row) := ∀ i, ¬ Hits y i

def Lowest (y : Row) (i j k : Idx) :=
  y j = -y i ∧ (y i).deg ≤ 0 ∧ (y i).deg ≤ (y k).deg

def Gap (y : Row) (k : Idx) :=
  Miss y ∧ ∃ i j, Tri i j k ∧ Lowest y i j k

variable {F : Frame} {y z : Row} {i j k : Idx}

theorem Tri.next (h : Tri i j k) : Tri j k i := ⟨h.2.1,h.2.2,h.1⟩

theorem Tri.swap (h : Tri i j k) : Tri j i k := ⟨h.1.symm,h.2.2.symm,h.2.1.symm⟩

theorem Tri.all (h : Tri i j k) (t : Idx) : t = i ∨ t = j ∨ t = k := by
  revert i j k t
  unfold Tri
  decide

theorem Tri.set (h : Tri i j k) : (univ : Finset Idx) = {i,j,k} := by
  ext t
  simpa using h.all t

theorem Tri.sum {M : Type*} [AddCommMonoid M] (h : Tri i j k) (f : Idx → M) :
    ∑ t, f t = f i + f j + f k := by
  rw [h.set]
  simp [h.1,h.2.1,h.2.2.symm,add_assoc]

theorem Tri.ext {Y : Type*} {u v : Idx → Y} (h : Tri i j k)
    (a : u i = v i) (b : u j = v j) (c : u k = v k) : u = v := by
  funext t
  rcases h.all t with rfl | rfl | rfl <;> assumption

theorem sides (k : Idx) : ∃ i j, Tri i j k := by
  revert k
  unfold Tri
  decide

theorem Lowest.swap (h : Lowest y i j k) : Lowest y j i k := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨Term.injective (by simp [a]),by simpa [a] using b,by simpa [a] using c⟩

theorem Gap.pair (g : Gap y k) (h : Tri i j k) : Lowest y i j k := by
  obtain ⟨_,u,v,t,e⟩ := g
  have d : u = i ∧ v = j ∨ u = j ∧ v = i := by
    clear e
    revert i j k u v
    unfold Tri
    decide
  rcases d with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact e
  exact e.swap

theorem Frame.Solves.sum (a : F.Solves y) (h : Tri i j k) :
    F.C + F.A i * (y i).pol + F.A j * (y j).pol + F.A k * (y k).pol = 0 := by
  unfold Solves at a
  rw [h.sum] at a
  simpa [add_assoc] using a

theorem Gap.eq (g : Gap y k) (h : Tri i j k) (a : F.Solves y) :
    F.C + F.A k * (y k).pol = (F.A j - F.A i) * (y i).pol := by
  have e := a.sum h
  rw [(g.pair h).1,Term.pol_neg] at e
  linear_combination e

end Mettapedia.Combinatorics.WitnessRigidity.GaussianStar
