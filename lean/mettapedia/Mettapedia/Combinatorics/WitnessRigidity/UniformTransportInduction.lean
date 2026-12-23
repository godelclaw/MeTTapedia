import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportSubtract

/-!
# A common induction principle for two couplings with the same margins
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {π ρ : X × Y → ℝ}

theorem trivial_of_empty (hj : Joint p q π) (h : ¬ (live p).Nonempty) :
    p = 0 ∧ q = 0 ∧ π = 0 := by
  have he : π = 0 := by
    ext ⟨x,y⟩
    exact (hj.nn _).eq_or_lt.elim Eq.symm fun hp =>
      (h ⟨x,mem_filter.mpr ⟨mem_univ _,hp.trans_le (hj.le_row x y)⟩⟩).elim
  exact ⟨funext fun x => by simp [← hj.row x,he],
    funext fun y => by simp [← hj.col y,he],he⟩

theorem block_induction (P : (X → ℝ) → (Y → ℝ) → (X × Y → ℝ) → (X × Y → ℝ) → Prop)
    (hj : Joint p q π) (hk : Joint p q ρ)
    (zero : P 0 0 0 0)
    (extend : ∀ (B : Block X Y), Within B.a π → Within B.b ρ → ∀ t : ℝ, 0 < t →
      ∀ p' q' π' ρ', P p' q' π' ρ' →
        P (p' + t • mark (rows B.a)) (q' + t • mark (cols B.a))
          (π' + t • mark B.a) (ρ' + t • mark B.b)) :
    P p q π ρ := by
  generalize he : (live π).card + (live ρ).card = n
  induction n using Nat.strong_induction_on generalizing p q π ρ with
  | h n ih =>
    by_cases h : (live p).Nonempty
    · obtain ⟨B,t,ht,h₁,h₂,hj',hk',hn⟩ := extract hj hk h
      rw [he] at hn
      have hh := ih _ hn hj' hk' (by
        intro C hl hr
        apply extend C
        · intro z hz
          have ha := mul_nonneg ht.le (mark_nn B.a z)
          exact ha.trans_lt (sub_pos.mp (hl z hz))
        intro z hz
        have ha := mul_nonneg ht.le (mark_nn B.b z)
        exact ha.trans_lt (sub_pos.mp (hr z hz))) rfl
      simpa only [sub_add_cancel] using extend B h₁ h₂ t ht _ _ _ _ hh
    obtain ⟨hp,hq,hl⟩ := trivial_of_empty hj h
    rw [hp,hq,hl,(trivial_of_empty hk h).2.2]
    exact zero


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
