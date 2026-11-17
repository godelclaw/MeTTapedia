import MettapediaFourColor.NativeCoreParity
import MettapediaFourColor.FourFoldParityDefects
import MettapediaFourColor.EulerianFourStarSupply

/-!
# A four-fold retaining an unmerged marked core

The folded opposite pair occupies positions zero and two. The marked core
is position one. A surviving edge from position one to position three
supplies a low neighbour after the fold. The merged degree is controlled
by the sum of the two folded degrees, rather than by absorbing them into
the exceptional core.
-/
namespace FourColor.NativeOffCoreFourDegree

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (legal : LegalPair R d)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "m" => q (neighbour R d 0)
local notation "c" => neighbour R d 1
local notation "C" => q c

include geometry four

theorem odd_label (i : Fin 4) (odd : i = 1 ∨ i = 3) :
    label R d (neighbour R d i) = neighbour R d i := by
  exact ite_eq_right (odd_neighbour_not_identified R d geometry four i odd)

theorem odd_away (i : Fin 4) (odd : i = 1 ∨ i = 3) :
    q (neighbour R d i) ≠ m := by
  intro same
  have equal := congrArg Subtype.val same
  change label R d (neighbour R d i) = label R d (neighbour R d 0) at equal
  rw [label_first] at equal
  exact odd_neighbour_not_identified R d geometry four i odd
    ((label_eq_first_iff R d _).mp equal)

theorem merged_degree : degree S m + 4 =
    degree R (neighbour R d 0) + degree R (neighbour R d 2) := by
  have fibre : Finset.univ.filter (fun u : V => label R d u = neighbour R d 0) =
      {R.vertOf d,neighbour R d 0,neighbour R d 2} := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,label_eq_first_iff,
      Identified,Finset.mem_insert,Finset.mem_singleton]
  have balance := folded_degree_balance R d geometry four minimum legal m
  change degree S m +
    ((removed R d).filter fun x => label R d (R.vertOf x) = label R d (neighbour R d 0)).card =
    (Finset.univ.filter fun x : R.D => label R d (R.vertOf x) = label R d (neighbour R d 0)).card
      at balance
  rw [label_first,erased_degree R d geometry four minimum,
    FourFoldParityDefects.whole_fibre_count,fibre] at balance
  have n1 := odd_neighbour_not_identified R d geometry four 1 (Or.inl rfl)
  have n3 := odd_neighbour_not_identified R d geometry four 3 (Or.inr rfl)
  have notOne : label R d (neighbour R d 1) ≠ neighbour R d 0 :=
    fun same => n1 ((label_eq_first_iff R d _).mp same)
  have notThree : label R d (neighbour R d 3) ≠ neighbour R d 0 :=
    fun same => n3 ((label_eq_first_iff R d _).mp same)
  simp only [notOne,notThree,ite_false,ite_true,Nat.mul_zero,Nat.add_zero] at balance
  have h0 := neighbour_away R d 0
  have h2 := neighbour_away R d 2
  simp [h0.symm,h2.symm,legal.distinct,four] at balance
  omega

theorem remaining_degree (i : Fin 4) (odd : i = 1 ∨ i = 3)
    (different : neighbour R d 1 ≠ neighbour R d 3) :
    degree S (q (neighbour R d i)) + 2 = degree R (neighbour R d i) := by
  have balance := NativeCoreFourUpper.degree_balance R d geometry four minimum legal
    (q (neighbour R d i)) (odd_away R d geometry four legal i odd)
  change degree S (q (neighbour R d i)) +
    2*(if label R d (neighbour R d 1) = label R d (neighbour R d i) then 1 else 0) +
    2*(if label R d (neighbour R d 3) = label R d (neighbour R d i) then 1 else 0) =
    degree R (label R d (neighbour R d i)) at balance
  rw [odd_label R d geometry four i odd,
    odd_label R d geometry four 1 (Or.inl rfl),
    odd_label R d geometry four 3 (Or.inr rfl)] at balance
  rcases odd with rfl | rfl
  · simpa only [ite_true,ite_eq_right different.symm,Nat.mul_one,Nat.mul_zero,
      Nat.add_zero] using balance
  · simpa only [ite_true,ite_eq_right different,Nat.mul_one,Nat.mul_zero,
      Nat.add_zero,Nat.zero_add] using balance

theorem original_away (v : FoldVertex R d) (away : v ≠ C) : v.val ≠ c := by
  intro same
  apply away
  apply Subtype.ext
  exact same.trans (odd_label R d geometry four 1 (Or.inl rfl)).symm

theorem upper
    (old : ∀ v, v ≠ c → degree R v ≤ 6)
    (sum : degree R (neighbour R d 0) + degree R (neighbour R d 2) ≤ 10) :
    ∀ v, v ≠ C → degree S v ≤ 6 := by
  intro v away
  by_cases merged : v = m
  · subst v
    have balance := merged_degree R d geometry four minimum legal
    omega
  · have balance := NativeCoreFourUpper.degree_balance R d geometry four minimum legal v merged
    have bound := old v.val (original_away R d geometry four legal v away)
    omega

theorem blocking_edge
    (blocked : (rotationPrimalGraph R).Adj c (neighbour R d 3)) :
    (rotationPrimalGraph S).Adj C (q (neighbour R d 3)) := by
  exact edge_preserved_away R d geometry four minimum legal
    (neighbour_away R d 1) (neighbour_away R d 3) blocked

theorem supplied_low
    (old : ∀ v, v ≠ c → degree R v ≤ 6)
    (blocked : (rotationPrimalGraph R).Adj c (neighbour R d 3)) :
    ∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4 := by
  have balance := remaining_degree R d geometry four minimum legal 3 (Or.inr rfl) blocked.ne
  have bound := old (neighbour R d 3) blocked.ne.symm
  exact ⟨q (neighbour R d 3),blocking_edge R d geometry four minimum legal blocked,by omega⟩

end
end FourColor.NativeOffCoreFourDegree
