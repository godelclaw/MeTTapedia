import Mettapedia.Combinatorics.WitnessRigidity.MomentPriceData

/-!
# Exact minimax estimation from moments, including nonlinear estimators
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
universe a
variable {A : Type a} [DecidableEq A] {s : Finset A} {v u : A → ℝ} {k : ℕ}
open CompletionMoment
def Estimates (k : ℕ) (s : Finset A) (v u : A → ℝ) (ε : ℝ)
    (Φ : (Fin (k+1) → ℝ) → ℝ) :=
  ∀ {X : Type a} [Fintype X] (p : X → ℝ) (f : X → A), Law p → (∀ x, f x ∈ s) →
    |mean p (u ∘ f) - Φ (data k p f v)| ≤ ε

theorem two_errors {x y z : ℝ} : |x - y| ≤ 2 * max |x - z| |y - z| := by
  calc
    _ = |(x-z) - (y-z)| := by ring_nf
    _ ≤ |x-z| + |y-z| := abs_sub _ _
    _ ≤ _ := by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)

theorem unavoidable (hv : Set.InjOn v s) (hs : s.card = k+2) (u : A → ℝ)
    (Φ : (Fin (k+1) → ℝ) → ℝ) :
    ∃ p : s → ℝ, Law p ∧ |remainder s v u| ≤
      |mean p (u ∘ Subtype.val) - Φ (data k p Subtype.val v)| := by
  let p := side s v 1
  let q := side s v (-1)
  have he : data k p Subtype.val v = data k q Subtype.val v := agree_iff.mp (side_agree hv hs)
  have hh := two_errors (x := mean p (u ∘ Subtype.val)) (y := mean q (u ∘ Subtype.val))
    (z := Φ (data k p Subtype.val v))
  change |contrast p q Subtype.val Subtype.val u| ≤ _ at hh
  rw [side_contrast,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  rcases le_max_iff.mp (le_of_mul_le_mul_left hh (by norm_num)) with h|h
  · exact ⟨p,side_law hv hs (by simp),h⟩
  rw [he] at h
  exact ⟨q,side_law hv hs (by simp),h⟩

theorem estimator_iff (hv : Set.InjOn v s) (hs : k + 2 ≤ s.card) (ε : ℝ) :
    (∃ Φ, Estimates k s v u ε Φ) ↔ Fits k s v u ε := by
  constructor
  · rintro ⟨Φ,h⟩
    rw [criterion hv hs]
    intro t ht hc
    obtain ⟨p,hp,ha⟩ := unavoidable (hv.mono (coe_subset.mpr ht)) hc u Φ
    exact ha.trans (h p Subtype.val hp (fun i => ht i.property))
  rintro ⟨P,hP,h⟩
  exact ⟨predict k P,fun _ _ hp hf => accuracy hp hf hP h⟩

theorem minimax (hv : Set.InjOn v s) (hs : k + 2 ≤ s.card) (u : A → ℝ) :
    ∃ t ⊆ s, t.card = k + 2 ∧ ∀ ε : ℝ,
      (∃ Φ, Estimates k s v u ε Φ) ↔ |remainder t v u| ≤ ε := by
  obtain ⟨t,ht,hc,h⟩ := optimum hv hs u
  exact ⟨t,ht,hc,fun ε => (estimator_iff hv hs ε).trans (h ε)⟩

end Mettapedia.Combinatorics.WitnessRigidity.MomentPrice
