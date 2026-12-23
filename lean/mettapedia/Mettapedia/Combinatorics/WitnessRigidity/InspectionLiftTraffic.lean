import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftOptimal

/-!
# A separate bound on the total number of readings at a single input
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
theorem load (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hx : 0 < p x)
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ b) :
    Fintype.card I * (weak V (f x) - b) ≤ ∑ a ∈ successes V (f x), (t (f x) a).card := by
  let S := successes V (f x)
  have he (i : I) : weak V (f x) - b ≤ (S.filter (fun a => i ∈ t (f x) a)).card := by
    have hh := card_filter_add_card_filter_not (s := S) (fun a => i ∈ t (f x) a)
    have hc : (S.filter (fun a => i ∉ t (f x) a)).card ≤ b := capacity hp hq h ht hx hb i
    change S.card - b ≤ _
    omega
  calc
    _ = ∑ _ : I, (weak V (f x) - b) := by simp
    _ ≤ ∑ i : I, (S.filter (fun a => i ∈ t (f x) a)).card := sum_le_sum fun i _ => he i
    _ = _ := by
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      simp

theorem traffic (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hx : 0 < p x)
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ b)
    (hr : ∀ a, V (f x) a → (t (f x) a).card ≤ r) :
    Fintype.card I * (weak V (f x) - b) ≤ weak V (f x) * r := by
  apply (load hp hq h ht hx hb).trans
  have hh := sum_le_sum (s := successes V (f x)) (fun a ha => hr a (mem_filter.mp ha).2)
  rw [sum_const,smul_eq_mul] at hh
  exact hh

theorem narrow {m n : ℕ} (hk : 2 ≤ k) (hn : k*r < n)
    (ht : n * (m-k) ≤ m*r) : m ≤ k+1 := by
  by_contra! h
  have hc : m-k ≥ 2 := by omega
  have hu : m ≤ k * (m-k) := by
    have he : m = (m-k) + k := by omega
    nlinarith [Nat.mul_le_mul hk hc]
  exact ((Nat.mul_lt_mul_of_pos_right hn (by omega : 0 < m-k)).trans_le ht).not_ge
    ((Nat.mul_le_mul_right r hu).trans_eq (by ring))

theorem narrow_counts (hp : Law p) (hq : Law q) (h : Deletions p q f g)
    (ht : Local t (unit V)) (hx : 0 < p x)
    (hb : ∀ y, 0 < q y → weak V (g y) ≤ k)
    (hr : ∀ a, V (f x) a → (t (f x) a).card ≤ r)
    (hk : 2 ≤ k) (hn : k*r < Fintype.card I) : weak V (f x) ≤ k+1 :=
  narrow hk hn (traffic hp hq h ht hx hb hr)

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
