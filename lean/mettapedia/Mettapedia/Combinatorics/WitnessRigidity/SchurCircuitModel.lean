import Mettapedia.Combinatorics.WitnessRigidity.SchurNineSix

/-!
# A short relation of minimum length has no unused coefficient
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

def Relation (w : I → ℚ) (A : Code I) := ∀ x ∈ A, tally w univ x = 0

structure Five (o : I) (w : I → ℚ) (A B C D E : Code I) : Prop where
  a : Letter A o
  b : Letter B o
  c : Letter C o
  d : Letter D o
  e : Letter E o
  target : w o ≠ 0
  rel : Relation w (A*(B*(C*(D*E))))

/-- Minimality only needs to rule out zero coefficients in alternative
relations on the same positions, allowing the codes to change. -/
def Dense (o : I) :=
  ∀ ⦃w A B C D E⦄, Five o w A B C D E → ∀ i, w i ≠ 0

structure Shortest (o : I) (w : I → ℚ) (A B C D E : Code I) : Prop extends Five o w A B C D E where
  few : (Ordinary o).card ≤ 13
  dense : Dense o

theorem Shortest.ne (p : Shortest o w A B C D E) : ∀ i, w i ≠ 0 := p.dense p.toFive

theorem Five.first (p : Five o w A B C D E) : Orth w univ A (B*(C*(D*E))) :=
  orth_iff.mpr p.rel

theorem Five.two (p : Five o w A B C D E) : Orth w univ (A*B) (C*(D*E)) := by
  rw [orth_iff,mul_assoc]
  exact p.rel

theorem Five.split (p : Five o w A B C D E) : Orth w univ (A*(B*C)) (D*E) := by
  simp only [orth_iff,mul_assoc]
  exact p.rel

theorem Shortest.shape (p : Shortest o w A B C D E) : Shape A o :=
  ⟨p.a,p.few,fun _ st => contract_four p.b p.c p.d p.e p.target p.a.full p.first st⟩

theorem Shortest.swap (p : Shortest o w A B C D E) : Shortest o w B A C D E :=
  ⟨⟨p.b,p.a,p.c,p.d,p.e,p.target,by rw [mul_left_comm]; exact p.rel⟩,p.few,p.dense⟩

theorem Shortest.left (p : Shortest o w A B C D E) : Shortest o w A C B D E :=
  ⟨⟨p.a,p.c,p.b,p.d,p.e,p.target,by rw [mul_left_comm C B]; exact p.rel⟩,p.few,p.dense⟩

theorem Shortest.right (p : Shortest o w A B C D E) : Shortest o w A B D C E :=
  ⟨⟨p.a,p.b,p.d,p.c,p.e,p.target,by rw [mul_left_comm D C]; exact p.rel⟩,p.few,p.dense⟩

theorem Shortest.last (p : Shortest o w A B C D E) : Shortest o w A B C E D :=
  ⟨⟨p.a,p.b,p.c,p.e,p.d,p.target,by rw [mul_comm E D]; exact p.rel⟩,p.few,p.dense⟩

theorem Shortest.rotate (p : Shortest o w A B C D E) : Shortest o w B C D E A :=
  p.swap.left.right.last

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
