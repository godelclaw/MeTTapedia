import Mettapedia.Combinatorics.WitnessRigidity.AgreementRepairPinned

/-!
# Bounds from list precision, with a linear bound for two readings
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport ObservationLaw
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] {Z : I → Type*}
variable {p r : X → ℝ} {q s : Y → ℝ}
variable {f : ∀ i, X → Z i} {g : ∀ i, Y → Z i}
open LayerTransport

theorem integer_test {M : ℕ} (hp : Law p) (hq : Law q) (hb : Blocked f g p q)
    (he : Empirical M p q) : 1 ≤ M * loss f g p q := by
  obtain ⟨m,hm,hk,h₁,h₂⟩ := he
  by_contra! h
  apply hb p q hp hq (fun _ hz => hz) (fun _ hz => hz)
  intro i
  apply resolved hp hq h₁ h₂ hm
  have hn (j : I) (_ : j ∈ univ) : 0 ≤ value p q (miss (f j) (g j)) :=
    value_nn hp hq fun x y => (unit_miss _ _ x y).1
  exact (mul_le_mul (by exact_mod_cast hk : (m:ℝ) ≤ M)
    (single_le_sum hn (mem_univ i)) (hn i (mem_univ _)) (Nat.cast_nonneg _)).trans_lt h

theorem via_lists [Nonempty I] {M : ℕ}
    (h : ∀ p : X → ℝ, ∀ q : Y → ℝ, Law p → Law q → Pinned I p q → Empirical M p q)
    (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) : Repair f g M := by
  apply (finite_criterion (Nat.cast_nonneg M)).mpr
  exact fun p q hp hq hb hk => integer_test hp hq hb (h p q hp hq hk)

theorem bound [Nonempty I] (f : ∀ i, X → Z i) (g : ∀ i, Y → Z i) :
    Repair f g (RationalTransport.ceiling I (X ⊕ Y)) :=
  via_lists (fun _ _ hp hq hk => pinned_size hp hq hk) f g

theorem two {T : Fin 2 → Type*} (f : ∀ i, X → T i) (g : ∀ i, Y → T i) :
    Repair f g (↑(min (Fintype.card X) (Fintype.card Y)) : ℝ) := by
  apply via_lists
  intro p q hp hq hk
  obtain ⟨s,t,hs,he,rfl,rfl⟩ := (Commitment.two hp hq).mp hk
  refine ⟨s.card,card_pos.mpr hs,le_min (card_le_univ s) (he.le.trans (card_le_univ t)),
    Counts.of_uniform,?_⟩
  rw [he]
  exact Counts.of_uniform

end Mettapedia.Combinatorics.WitnessRigidity.AgreementRepair
