import Mettapedia.Combinatorics.WitnessRigidity.SharpPairsCriterion

/-!
# Equivalence between extremal boards and the binary array test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
open Finset Matrix MvPolynomial PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

open BinaryRealization DisjointCosets

variable [Field K] {V : Submodule K (J → K)} {j : Fin r → J} [Fintype J]

theorem to_array [Fintype σ] {U : σ → Set (Fin r × J)} (lam : Laminar U)
    (rect : Rectangles U) (big : Large (board K U)) (spark : Spark (board K U))
    (dim : WideMinors.count (board K U) = a) (hit : Attains (board K U) j) : ArrayTest K a j := by
  have inj := distinct (live big hit)
  by_cases pos : 0 < a
  swap
  · rw [Nat.eq_zero_of_le_zero (Nat.not_lt.mp pos)]
    exact empty K inj
  have room : a ≤ r := by
    obtain ⟨s,T,f,sat⟩ := big.close
    rw [← dim,sat.count big f]
    simpa using card_le_univ s
  obtain ⟨B,li,one,bits,span⟩ := SharpPairs.basis lam rect big pos dim hit
  refine ⟨room,inj,B,fun _ => one,bits,fun c hc => ?_,fun l hl => ?_⟩
  · exact basis_restrict li span (j ∘ c) (sees lam rect big dim hit c hc)
  apply contains_basis room span dim
  obtain ⟨g,gp⟩ := exists_content (minors (board K U))
  obtain ⟨p,hp⟩ := gp.1 l
  have ne := spark l hl
  rw [hp] at ne
  exact lt_of_lt_of_le (card_pos.mpr (support_nonempty.mpr (right_ne_zero_of_mul ne)))
    (GenericCompletion.bound lam rect big gp hl hp)

theorem realize (wide : r < Fintype.card J) (test : ArrayTest K a j) : Realized K a j := by
  obtain ⟨room,hj,B,one,bits,target,each⟩ := test
  obtain ⟨s,D,e,h,eq,card⟩ := place room B bits one
  have spark : Spark (hybrid s D) := by
    intro l hl
    obtain ⟨c,hc,ne⟩ := each l hl
    exact extend_basis e B eq hl hc ne
  have big : Large (hybrid s D) := ⟨j,spark _ hj⟩
  have dim : WideMinors.count (model s D) = a := by
    unfold WideMinors.count
    rw [h.constants_eq big]
    exact (GenericCompletion.dim wide big).trans card
  obtain ⟨g,gp,fac⟩ := h.factor wide big
  refine ⟨tiles s D,BinaryRealization.apart s D,BinaryRealization.laminar s D,
    BinaryRealization.rectangles s D,fun l hl => h.live (spark l hl),dim,
    ⟨g,_,gp,fac j,?_⟩,h.large big⟩
  change (WideMinors.count (model s D)).factorial * (minors (hybrid s D) j).support.card = _
  rw [dim,← card]
  apply GenericCompletion.sharp s D hj
  intro x hx
  obtain ⟨c,hc,rfl⟩ := label x (hx.trans card)
  exact (free_iff e B eq hc).mpr (target c hc)

theorem equivalence (wide : r < Fintype.card J) : Realized K a j ↔ ArrayTest K a j := by
  constructor
  · rintro ⟨_,_,lam,rect,spark,dim,hit,big⟩
    exact to_array lam rect big spark dim hit
  exact SharpPairs.realize wide

end Mettapedia.Combinatorics.WitnessRigidity.SharpPairs
