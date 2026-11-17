import MettapediaFourColor.NativeOddPairSupply

/-!
# Even-valent moves retain an adjacent odd pair

A two-star deletion retains every other vertex's parity and adjacency.
A legal four-fold cannot identify both odd endpoints, since they are
adjacent. Its merged degree is odd precisely when one endpoint is folded.
This supplies smaller obstructions on the actual native map carriers.
-/
namespace FourColor.NativeOddPairEvenMoves

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeOddPairSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)

section Two
variable (two : degree R (R.vertOf d) = 2) (nonbase : 3 < Fintype.card V)
  (a b : V) (only : Only R a b)
local notation "S" => EulerianTwoStar.reduced R d geometry two nonbase
local notation "q" => EulerianTwoStar.projectVertex R d geometry two nonbase

include two only in
theorem two_away (x : V) (hit : x = a ∨ x = b) : x ≠ R.vertOf d := by
  intro same
  have odd := (only x).mpr hit
  rw [same,two] at odd
  exact (by decide : ¬ Odd 2) odd

include only in
theorem two_only : Only S (q a) (q b) := by
  intro v
  rw [NativeCoreParity.two_parity R d geometry two nonbase v,only v.val]
  have av := EulerianTwoStar.project_value R d geometry two nonbase a
    (two_away R d two a b only a (Or.inl rfl))
  have bv := EulerianTwoStar.project_value R d geometry two nonbase b
    (two_away R d two a b only b (Or.inr rfl))
  constructor
  · rintro (same | same)
    · exact Or.inl (Subtype.ext (same.trans av.symm))
    · exact Or.inr (Subtype.ext (same.trans bv.symm))
  · rintro (same | same)
    · exact Or.inl ((congrArg Subtype.val same).trans av)
    · exact Or.inr ((congrArg Subtype.val same).trans bv)

include only in
theorem two_edge (edge : (rotationPrimalGraph R).Adj a b) :
    (rotationPrimalGraph S).Adj (q a) (q b) := by
  apply (EulerianTwoStar.induced_adjacency R d geometry two nonbase _ _).mpr
  rw [EulerianTwoStar.project_value R d geometry two nonbase a
      (two_away R d two a b only a (Or.inl rfl)),
    EulerianTwoStar.project_value R d geometry two nonbase b
      (two_away R d two a b only b (Or.inr rfl))]
  exact edge

end Two

section Four
open EulerianFourStar
variable (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)
  (legal : LegalPair R d) (a b : V) (only : Only R a b)
  (edge : (rotationPrimalGraph R).Adj a b)

local notation "S" => reduced R d geometry four minimum legal
local notation "q" => vertexLabel R d legal
local notation "m" => q (neighbour R d 0)

include four only in
theorem four_away (x : V) (hit : x = a ∨ x = b) : x ≠ R.vertOf d := by
  intro same
  have odd := (only x).mpr hit
  rw [same,four] at odd
  exact (by decide : ¬ Odd 4) odd

theorem away_fibre (v : FoldVertex R d) (away : v ≠ m) (u : V) :
    v = q u ↔ v.val = u := by
  constructor
  · intro same
    have labels : label R d v.val = label R d u :=
      (label_retained R d v).trans (congrArg Subtype.val same)
    rcases equal_labels R d labels with equal | ⟨hit,_⟩
    · exact equal
    · apply False.elim
      apply away
      apply Subtype.ext
      exact (label_retained R d v).symm.trans
        (((label_eq_first_iff R d _).mpr hit).trans (label_first R d).symm)
  · intro same
    apply Subtype.ext
    exact (label_retained R d v).symm.trans (congrArg (label R d) same)

theorem merged_fibre (u : V) (away : u ≠ R.vertOf d) :
    m = q u ↔ u = neighbour R d 0 ∨ u = neighbour R d 2 := by
  constructor
  · intro same
    have labels := congrArg Subtype.val same
    change label R d (neighbour R d 0) = label R d u at labels
    rw [label_first] at labels
    exact ((label_eq_first_iff R d u).mp labels.symm).resolve_left away
  · rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext ((label_first R d).trans (label_third R d).symm)

include only edge in
theorem four_only : Only S (q a) (q b) := by
  have notBoth : ¬ (Odd (degree R (neighbour R d 0)) ∧
      Odd (degree R (neighbour R d 2))) := by
    rintro ⟨first,second⟩
    rcases (only _).mp first with ha | hb <;> rcases (only _).mp second with hc | hd
    · exact legal.distinct (ha.trans hc.symm)
    · exact legal.nonadjacent (by rw [ha,hd]; exact edge)
    · exact legal.nonadjacent (by rw [hb,hc]; exact edge.symm)
    · exact legal.distinct (hb.trans hd.symm)
  intro v
  by_cases merged : v = m
  · subst v
    have balance := NativeOffCoreFourDegree.merged_degree R d geometry four minimum legal
    have parity : Odd (degree S m) ↔
        Odd (degree R (neighbour R d 0)) ∨ Odd (degree R (neighbour R d 2)) := by
      simp only [Nat.odd_iff] at notBoth ⊢
      omega
    rw [parity,only,only,
      merged_fibre R d legal a (four_away R d four a b only a (Or.inl rfl)),
      merged_fibre R d legal b (four_away R d four a b only b (Or.inr rfl))]
    aesop
  · rw [NativeCoreParity.four_parity R d geometry four minimum legal v merged,only,
      away_fibre R d legal v merged a,away_fibre R d legal v merged b]

include only edge in
theorem four_edge : (rotationPrimalGraph S).Adj (q a) (q b) :=
  edge_preserved_away R d geometry four minimum legal
    (four_away R d four a b only a (Or.inl rfl))
    (four_away R d four a b only b (Or.inr rfl)) edge

end Four
end
end FourColor.NativeOddPairEvenMoves
