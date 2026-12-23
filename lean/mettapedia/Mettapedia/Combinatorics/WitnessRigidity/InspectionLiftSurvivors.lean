import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftRepresentation

/-!
# Surviving checks on a single record form a covering design
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W] {A : I → Type*}
variable {p : X → ℝ} {q : Y → ℝ} {f : X → ∀ i, A i} {g : Y → ∀ i, A i}
variable {t : (∀ i, A i) → W → Finset I} {w : (∀ i, A i) → W → ℝ}
variable {k r : ℕ}
variable {V : (∀ i, A i) → W → Prop}
open CompletionMoment
variable {x : X} {b : ℕ}
def successes {Z : Type*} (V : Z → W → Prop) (z : Z) := univ.filter (V z)
def survivors (t : (∀ i, A i) → W → Finset I) (V : (∀ i, A i) → W → Prop)
    (z : ∀ i, A i) (i : I) := (successes V z).filter (fun a => i ∉ t z a)

omit [Fintype W] [Fintype I] [DecidableEq I] in
theorem neighbor (hp : Law p) (hq : Law q) (h : Deletions p q f g) (hx : 0 < p x)
    (i : I) : ∃ y, 0 < q y ∧ omitAt i (f x) = omitAt i (g y) := by
  obtain ⟨π,hπ,ha⟩ := (equal_iff hp.nn hq.nn).mp (h i)
  have he : 0 < ∑ y, π (x,y) := (hπ.row x).symm ▸ hx
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero he.ne'
  have hu := (hπ.nn _).lt_of_ne hy.symm
  exact ⟨y,hu.trans_le (hπ.le_col x y),ha x y hu⟩

omit [Fintype I] in
theorem capacity (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hx : 0 < p x)
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ b) (i : I) :
    (survivors t V (f x) i).card ≤ b := by
  obtain ⟨y,hy,he⟩ := neighbor hp hq h hx i
  suffices survivors t V (f x) i ⊆ successes V (g y) from
    (card_le_card this).trans (hb y hy)
  intro a ha
  obtain ⟨ha',hn⟩ := mem_filter.mp ha
  apply mem_filter.mpr
  refine ⟨mem_univ _,(CompletionMoment.replay.mp ht (f x) (g y) a (mem_filter.mp ha').2 ?_).2⟩
  intro j hj
  exact congrFun he ⟨j,fun hh => hn (hh ▸ hj)⟩

theorem design (hn : ¬ Exposes p q f g t (unit V) k)
    (hx : mass p f (f x) ≠ mass q g (f x)) {s : Finset W}
    (hs : s ⊆ successes V (f x)) (hc : s.card ≤ k) :
    ∃ i, s ⊆ survivors t V (f x) i := by
  have he : s.biUnion (t (f x)) ≠ univ := fun h =>
    hn ⟨f x,hx,s,hc,fun a ha => (CompletionMoment.active V _ _).mpr (mem_filter.mp (hs ha)).2,h⟩
  obtain ⟨i,hi⟩ := not_forall.mp (mt eq_univ_of_forall he)
  exact ⟨i,fun a ha => mem_filter.mpr ⟨hs ha,fun h => hi (mem_biUnion.mpr ⟨a,ha,h⟩)⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
