import Mettapedia.Combinatorics.WitnessRigidity.LocalProbeCover
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Support bounds and deterministic tests on every ball
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
open scoped Classical
open Finset
variable {X J K : Type*} [Field K] {S : Finset X} {move : J → X → X}
  {weight : J → X → K} {d : ℕ} {p q : X → K}

theorem density [DecidableEq K] (sys : System S move weight) (h : Degree S move weight d p)
    {x : X} (a : x ∈ S) (n : p x ≠ 0) :
    S.card ≤ 2^d * (S.filter fun y => p y ≠ 0).card := by
  obtain ⟨A,u,_,t⟩ := cover sys h a n
  let R := S.filter fun y => p y ≠ 0
  let U (l : List J) := S.filter fun y => p (walk move l y) ≠ 0
  have b (l) : (U l).card ≤ R.card := by
    refine card_le_card_of_injOn (walk move l) ?_ (sys.inj l).injOn
    intro y f
    obtain ⟨s,v⟩ := mem_filter.mp f
    exact mem_filter.mpr ⟨sys.closed l s,v⟩
  have s : S ⊆ A.biUnion U := by
    intro y v
    obtain ⟨l,m,e⟩ := t y v
    exact mem_biUnion.mpr ⟨l,m,mem_filter.mpr ⟨v,e⟩⟩
  calc S.card
    _ ≤ (A.biUnion U).card := card_le_card s
    _ ≤ ∑ l ∈ A, (U l).card := card_biUnion_le
    _ ≤ ∑ _l ∈ A, R.card := sum_le_sum (fun l _ => b l)
    _ = A.card * R.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ u

theorem on_ball (sys : System S move weight) (h : Degree S move weight d p)
    {x : X} (a : x ∈ S) (zero : ∀ l : List J, l.length ≤ d → p (walk move l x) = 0) :
    ∀ y ∈ S, p y = 0 := by
  intro y f
  by_contra v
  obtain ⟨A,_,k,t⟩ := cover sys h f v
  obtain ⟨l,j,n⟩ := t x a
  exact n (zero l (k l j))

end Mettapedia.Combinatorics.WitnessRigidity.LocalProbe
