import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeAffine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A uniform list of at most two to the degree many tests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset
variable {X J K : Type*} [Field K] {S : Finset X} {move : J → X → X}
  {weight : J → X → K} {d : ℕ} {p q : X → K}

def walk (move : J → X → X) : List J → X → X
  | [], x => x
  | i::l, x => move i (walk move l x)

theorem System.closed (sys : System S move weight) (l : List J) {x : X} (a : x ∈ S) :
    walk move l x ∈ S := by
  induction l with
  | nil => exact a
  | cons i l ih => exact sys.inside i _ ih

theorem System.inj (sys : System S move weight) (l : List J) :
    Function.Injective (walk move l) := by
  induction l with
  | nil => exact fun _ _ h => h
  | cons i l ih => exact (sys.injective i).comp ih

def Covers (S : Finset X) (move : J → X → X) (d : ℕ) (p : X → K) :=
  ∃ A : Finset (List J), A.card ≤ 2^d ∧ (∀ l ∈ A, l.length ≤ d) ∧
    ∀ x ∈ S, ∃ l ∈ A, p (walk move l x) ≠ 0

theorem all (d : ℕ) (h : ∀ x ∈ S, p x ≠ 0) : Covers S move d p := by
  refine ⟨{[]},?_,by simp,fun x a => ⟨[],by simp,h x a⟩⟩
  rw [card_singleton]
  exact Nat.one_le_pow _ _ (by decide)

theorem cover (sys : System S move weight) (h : Degree S move weight d p)
    {x : X} (a : x ∈ S) (n : p x ≠ 0) : Covers S move d p := by
  induction d generalizing p x with
  | zero =>
    rw [Degree] at h
    exact all _ fun y u => (h x a y u) ▸ n
  | succ d ih =>
    by_cases v : ∀ i y, y ∈ S → p (move i y) = p y
    · exact all _ fun y u => (sys.connected p v x a y u) ▸ n
    push Not at v
    obtain ⟨i,y,m,t⟩ := v
    rw [Degree] at h
    obtain ⟨g,b,r⟩ := h i
    have e : g y ≠ 0 := fun z => t (sub_eq_zero.mp (by rw [r y m,z,mul_zero]))
    obtain ⟨A,u,k,w⟩ := ih b m e
    refine ⟨A ∪ A.image (List.cons i),?_,?_,?_⟩
    · refine (card_union_le _ _).trans ?_
      rw [pow_succ,Nat.mul_two]
      exact Nat.add_le_add u (card_image_le.trans u)
    · intro l f
      rcases mem_union.mp f with f|f
      · exact Nat.le_succ_of_le (k l f)
      obtain ⟨l,q,rfl⟩ := mem_image.mp f
      exact Nat.succ_le_succ (k l q)
    intro z f
    obtain ⟨l,j,o⟩ := w z f
    by_cases q : p (walk move l z) = 0
    · refine ⟨i::l,mem_union_right _ (mem_image_of_mem _ j),?_⟩
      have m := sys.closed l f
      have b := r _ m
      rw [q,sub_zero] at b
      exact b.symm ▸ mul_ne_zero (sys.unit i _ m) o
    exact ⟨l,mem_union_left _ j,q⟩

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
