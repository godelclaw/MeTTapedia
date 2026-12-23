import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceEstimator

/-!
# Exact tests for separation of locally verified witness counts
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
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
theorem moments (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k) :
    Agree k p q (weak V ∘ f) (weak V ∘ g) Nat.cast := by
  intro P hd
  have hh := no_cover hp hq h ht hn P hd
  simp only [count] at hh
  exact sub_eq_zero.mpr hh

theorem limit (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hn : ¬ Exposes p q f g t (unit V) k)
    {s : Finset ℕ} (hs : Within s p q (weak V ∘ f) (weak V ∘ g))
    (hc : k + 2 ≤ s.card) (u : ℕ → ℝ) :
    ∃ a ⊆ s, a.card = k + 2 ∧ |contrast p q f g (u ∘ weak V)| ≤
      2 * |remainder a Nat.cast u| * gap p q (weak V ∘ f) (weak V ∘ g) := by
  obtain ⟨a,ha,he,hm⟩ := optimum (Nat.cast_injective (R := ℝ) |>.injOn) hc u
  exact ⟨a,ha,he,bound hp hq hs (moments hp hq h ht hn) ((hm _).mpr le_rfl)⟩

theorem threshold (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) {s : Finset ℕ}
    (hs : Within s p q (weak V ∘ f) (weak V ∘ g))
    (hc : k + 2 ≤ s.card) (u : ℕ → ℝ)
    (hd : ∀ a ⊆ s, a.card = k + 2 → 2 * |remainder a Nat.cast u| <
      |contrast p q f g (u ∘ weak V)|) : Exposes p q f g t (unit V) k := by
  by_contra hn
  obtain ⟨a,ha,hk,hl⟩ := limit hp hq h ht hn hs hc u
  exact (hd a ha hk).not_ge (hl.trans
    (mul_le_of_le_one_right (by positivity) (gap_le hp hq _ _)))

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
