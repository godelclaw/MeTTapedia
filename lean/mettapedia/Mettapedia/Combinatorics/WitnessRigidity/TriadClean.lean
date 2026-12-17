import Mettapedia.Combinatorics.WitnessRigidity.TriadCheap

/-!
# Keeping all triples touching a selected site outside a small deletion set
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {I : Type*} [DecidableEq I] {S : I → X → Prop} {B : Finset (Finset I)}

def Repairs (q : X → Y) (E : X) (S : I → X → Prop) (B : Finset (Finset I)) :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ({i,j,k} : Finset I) ∉ B →
    ∀ x, S i x → ∀ y, S j y → ∀ z, S k z → Can q E (x+y+z)

theorem clean_star [Fintype I] (p : Reader q E V) {d : ℕ} (three : ∀ t ∈ B, #t = 3)
    (r : Repairs q E S B) (many : Rich p.axis S (#(heavy B d)+d+2)) :
    ∃ D : Finset I, #D ≤ 3*d ∧ Star p (fun i x => i ∉ D ∧ S i x) := by
  obtain ⟨i,j,k,x,y,z,ij,ik,jk,a,b,c,f,g,h,u,v⟩ := low_triangle three many
  let A : Finset I := {i,j,k}
  have eq : #A = 3 := by simp [A,ij,ik,jk]
  have low (l : I) (t : l ∈ A) : #(star B l) ≤ d := by
    simp only [A,mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|rfl <;> assumption
  obtain ⟨D,s,avoid,hit⟩ := remove three (le_of_eq eq) g low
  rw [eq] at s
  refine ⟨D,s,i,j,k,x,y,z,ij,ik,jk,⟨avoid _ (by simp [A]),a⟩,
    ⟨avoid _ (by simp [A]),b⟩,⟨avoid _ (by simp [A]),c⟩,f,?_⟩
  intro l m n key lm ln mn w h₁ t h₂ o h₃
  apply r l m n lm ln mn _ w h₁.2 t h₂.2 o h₃.2
  intro bad
  obtain ⟨y,e,mem⟩ := hit n (by simpa [A] using key) _ bad (by simp)
  simp only [mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl
  · exact h₁.1 mem
  · exact h₂.1 mem
  exact h₃.1 mem

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
