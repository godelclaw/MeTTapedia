import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftSurvivors

/-!
# Counting positions and intersections of adaptive traces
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
variable [DecidableEq W]
omit [DecidableEq W] in
theorem capacity_bound (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    (hx : 0 < p x) (hd : mass p f (f x) ≠ mass q g (f x))
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ b) :
    (weak V (f x)).choose k ≤ Fintype.card I * b.choose k := by
  let U := fun i => (survivors t V (f x) i).powersetCard k
  have he : (successes V (f x)).powersetCard k ⊆ univ.biUnion U := by
    intro s hs
    obtain ⟨hm,hc⟩ := mem_powersetCard.mp hs
    obtain ⟨i,hi⟩ := design hn hd hm hc.le
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_powersetCard.mpr ⟨hi,hc⟩⟩
  have hh (i : I) (_ : i ∈ univ) : (U i).card ≤ b.choose k := by
    unfold U
    rw [card_powersetCard]
    exact Nat.choose_le_choose k (capacity hp hq h ht hx hb i)
  have hc := (card_le_card he).trans (card_biUnion_le_card_mul univ U _ hh)
  rw [card_powersetCard,card_univ] at hc
  exact hc

def common (t : (∀ i, A i) → W → Finset I) (z : ∀ i, A i) (a : Finset W) :=
  univ.filter (fun i => ∀ j ∈ a, i ∈ t z j)

omit [DecidableEq W] in
theorem every_subset (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    (hx : 0 < p x) (hd : mass p f (f x) ≠ mass q g (f x))
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ k)
    {s : Finset W} (hs : s ∈ (successes V (f x)).powersetCard k) :
    ∃ i, survivors t V (f x) i = s := by
  obtain ⟨hm,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨i,hi⟩ := design hn hd hm hc.le
  exact ⟨i,(eq_of_subset_of_card_le hi ((capacity hp hq h ht hx hb i).trans hc.ge)).symm⟩

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
