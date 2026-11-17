import MettapediaFourColor.NativeOddPairEvenMoves
import MettapediaFourColor.NativeOddPairThreeMove

/-!
# Fisk's odd-pair obstruction for literal spherical triangular maps

Intrinsic two-, three- and four-valent reductions strictly decrease the
actual dart count while transporting a hypothetical adjacent odd pair.
Curvature always supplies such a move. Thus the pair cannot exist.
No colouring theorem or configuration certificate is used.

The clique consequence supplies a genuine odd vertex outside the triangular
seam of a cap containing an odd hub. This is the budget consumer needed
when choosing whether to retain or delete that hub.
-/
namespace FourColor.NativeOddPairExclusion

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeOddPairSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem exclude (R : RotationSystem V E) (geometry : Geometry R)
    (a b : V) (only : Only R a b) (edge : (rotationPrimalGraph R).Adj a b) : False := by
  generalize size : Fintype.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | h n ih =>
    have oddA := (only a).mpr (Or.inl rfl)
    have nonbase := NativeOddPairSupply.nonbase R geometry a oddA
    by_cases hasTwo : ∃ v, degree R v = 2
    · obtain ⟨v,two⟩ := hasTwo
      obtain ⟨d,source⟩ := vertex_surjective R geometry v
      have two' : degree R (R.vertOf d) = 2 := by rw [source]; exact two
      let S := EulerianTwoStar.reduced R d geometry two' nonbase
      let q := EulerianTwoStar.projectVertex R d geometry two' nonbase
      have smaller : Fintype.card S.D < n := by
        rw [← size]
        exact EulerianTwoStar.strict_darts R d geometry two' nonbase
      exact ih (Fintype.card S.D) smaller S
        (EulerianTwoStar.sphere_reduced R d geometry two' nonbase) (q a) (q b)
        (NativeOddPairEvenMoves.two_only R d geometry two' nonbase a b only)
        (NativeOddPairEvenMoves.two_edge R d geometry two' nonbase a b only edge) rfl
    · have minimum : ∀ v, 3 ≤ degree R v := by
        intro v
        have lower := NativeTriangularMinimum.minimum_two R geometry v
        have notTwo : degree R v ≠ 2 := fun equal => hasTwo ⟨v,equal⟩
        omega
      obtain ⟨v,low⟩ := NativeOddPairSupply.low R geometry a b only
      have cases : degree R v = 3 ∨ degree R v = 4 := by have := minimum v; omega
      rcases cases with three | four
      · have oddV : Odd (degree R v) := by rw [three]; decide
        obtain ⟨other,adjacent,only'⟩ : ∃ w, (rotationPrimalGraph R).Adj v w ∧ Only R v w := by
          rcases (only v).mp oddV with rfl | rfl
          · exact ⟨b,edge,only⟩
          · exact ⟨a,edge.symm,fun x => (only x).trans or_comm⟩
        obtain ⟨d,source,target⟩ := adjacent
        have three' : degree R (R.vertOf d) = 3 := by rw [source]; exact three
        have zero : NativeThreeStar.neighbour R d 0 = other := by
          simpa only [NativeThreeStar.neighbour,NativeThreeStar.reverse,
            NativeThreeStar.spoke,Fin.val_zero,pow_zero,Equiv.Perm.one_apply] using target
        have initial : Only R (R.vertOf d) (NativeThreeStar.neighbour R d 0) := by
          simpa only [source,zero] using only'
        let S := NativeThreeStar.reduced R d geometry three'
        let q := NativeThreeStar.project R d geometry three'
        have smaller : Fintype.card S.D < n := by
          have strict := NativeThreeStar.strict_darts R d geometry three'
          change Fintype.card S.D < Fintype.card R.D at strict
          omega
        exact ih (Fintype.card S.D) smaller S
          (NativeThreeStar.sphere_reduced R d geometry three')
          (q (NativeThreeStar.neighbour R d 1)) (q (NativeThreeStar.neighbour R d 2))
          (NativeOddPairThreeMove.only_reduced R d geometry three' initial)
          (NativeOddPairThreeMove.edge_reduced R d geometry three') rfl
      · obtain ⟨d,source⟩ := vertex_surjective R geometry v
        have four' : degree R (R.vertOf d) = 4 := by rw [source]; exact four
        obtain ⟨x,_,four'',legal⟩ :=
          EulerianFourStarSupply.supplied_fold R d geometry four' minimum
        let S := EulerianFourStar.reduced R x geometry four'' minimum legal
        let q := EulerianFourStar.vertexLabel R x legal
        have smaller : Fintype.card S.D < n := by
          have strict := EulerianFourStar.reduced_strict_darts R x geometry four'' minimum legal
          change Fintype.card S.D < Fintype.card R.D at strict
          omega
        exact ih (Fintype.card S.D) smaller S
          (EulerianFourStar.sphere_reduced R x geometry four'' minimum legal) (q a) (q b)
          (NativeOddPairEvenMoves.four_only R x geometry four'' minimum legal a b only edge)
          (NativeOddPairEvenMoves.four_edge R x geometry four'' minimum legal a b only edge) rfl

theorem odd_outside_clique (R : RotationSystem V E) (geometry : Geometry R)
    (boundary : Finset V) (clique : (rotationPrimalGraph R).IsClique (boundary : Set V))
    (small : boundary.card ≤ 3) (h : V) (odd : Odd (degree R h)) :
    ∃ v, v ∉ boundary ∧ Odd (degree R v) := by
  by_contra absent
  push Not at absent
  let all := Finset.univ.filter (fun v : V => Odd (degree R v))
  have subset : all ⊆ boundary := by
    intro v member
    by_contra outside
    exact absent v outside (Finset.mem_filter.mp member).2
  have bound := (Finset.card_le_card subset).trans small
  have positive : 0 < all.card := Finset.card_pos.mpr
    ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,odd⟩⟩
  have even := NativeOddPairSupply.odd_card_even R
  change Even all.card at even
  have two : all.card = 2 := by simp only [Nat.even_iff] at even; omega
  obtain ⟨a,b,different,equal⟩ := Finset.card_eq_two.mp two
  have memberA : a ∈ all := by rw [equal]; simp
  have memberB : b ∈ all := by rw [equal]; simp
  have only : Only R a b := by
    intro v
    have member : v ∈ all ↔ Odd (degree R v) := by simp [all]
    rw [← member,equal]
    simp
  exact exclude R geometry a b only (clique (subset memberA) (subset memberB) different)

end
end FourColor.NativeOddPairExclusion
