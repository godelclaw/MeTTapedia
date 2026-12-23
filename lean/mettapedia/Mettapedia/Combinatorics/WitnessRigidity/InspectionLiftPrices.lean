import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftEmbedding

/-!
# Simultaneous lower bounds for the total length and every successful verification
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
omit [DecidableEq W] [DecidableEq I] [Fintype I] in
theorem different (hp : Law p) (hq : Law q) (hx : 0 < p x) (hm : k < weak V (f x))
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ k) : mass p f (f x) ≠ mass q g (f x) := by
  have he : mass q g (f x) = 0 := by
    refine sum_eq_zero fun y _ => ?_
    rcases (hq.nn y).eq_or_lt with hy|hy
    · simp [← hy]
    have hn : g y ≠ f x := fun he => hm.not_ge (he ▸ hb y hy)
    simp [hn]
  exact ((hx.trans_le (le_mass hp.nn f x)).ne').trans_eq he.symm

omit [DecidableEq W] in
theorem prices (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    (hx : 0 < p x) (hm : k < weak V (f x))
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ k) :
    (weak V (f x)).choose k ≤ Fintype.card I ∧
    ∀ a, V (f x) a → (weak V (f x) - 1).choose k ≤ (t (f x) a).card := by
  have hd := different hp hq hx hm hb
  constructor
  · simpa only [Nat.choose_self,mul_one] using capacity_bound hp hq h ht hn hx hd hb
  intro a ha
  have hu : ({a} : Finset W) ⊆ successes V (f x) :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ha⟩)
  have he : common t (f x) {a} = t (f x) a := by ext i; simp [common]
  simpa only [card_singleton,he] using conjunction hp hq h ht hn hx hd hb hu

omit [DecidableEq W] in
theorem obstruction (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    (hx : 0 < p x) (hm : k < weak V (f x))
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ k)
    (hc : Fintype.card I = (weak V (f x)).choose k) :
    ∃ e : ↥((successes V (f x)).powersetCard k) ≃ I,
      ∀ s a, V (f x) a → (e s ∈ t (f x) a ↔ a ∉ s.val) :=
  rigid hp hq h ht hn hx (different hp hq hx hm hb) hb hc

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
