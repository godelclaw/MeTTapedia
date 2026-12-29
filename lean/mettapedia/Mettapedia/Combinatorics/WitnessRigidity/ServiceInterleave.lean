import Mettapedia.Combinatorics.WitnessRigidity.ServicePotential

/-!
# Sharp parallel repetition for arbitrary sequential interleavings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset
open scoped Classical BigOperators

noncomputable section

variable {I C Z J : Type*} [Fintype I] [Fintype Z] [Fintype J]
variable {M : (I → Z) → I → C} {S : Finset I} {a : I → Z} {i : I} {c : C}
variable {o : I → J} {w : J → C → Z → ℚ} {g : J → ℚ → ℚ} {p : J → ℚ}
variable {T : J → ℕ → ℚ → ℚ}

theorem MaxValue.bound (h : MaxValue w g T) (hs : Sequential M S a)
    (hp : ∀ j, 0 ≤ p j) : reward o w g M S a p ≤ potential o T S p := by
  induction hs generalizing p with
  | done a => simp [reward_zero,potential,sites,h.start]
  | @step s i hi a c hc _ ih =>
    rw [reward_step hi hc]
    refine le_trans (sum_le_sum fun z _ => ih z (h.advance_nonneg hp (o i) c z)) ?_
    exact potential_move hi (fun _ _ _ => mul_le_mul_of_nonneg_right) h hp (h.upper _ _ _ _)

theorem MaxValue.attain [Nonempty C] (h : MaxValue w g T) (o : I → J) (S : Finset I)
    (a : I → Z) (hp : ∀ j, 0 ≤ p j) :
    ∃ M, Sequential M S a ∧ reward o w g M S a p = potential o T S p := by
  induction S using Finset.induction_on generalizing a p with
  | empty =>
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨fun _ _ => c,.done a,by simp [reward_zero,potential,sites,h.start]⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc⟩ := h.sharp (o i) (sites o s (o i)).card (p (o i))
    choose N hn he using fun z =>
      ih (Function.update a i z) (h.advance_nonneg hp (o i) c z)
    let M (x : I → Z) (j : I) := if j = i then c else N (x i) x j
    have hm (x) (_ : Outside (insert i s) a x) : M x i = c := by simp [M]
    have eq (z x) (hx : Outside s (Function.update a i z) x) (j) (hj : j ∈ s) :
        N z x j = M x j := by
      have hh := ((outside_update hi).mp hx).2
      simp [M,hh,show j ≠ i by rintro rfl; exact hi hj]
    refine ⟨M,.step hi c hm (fun z => (hn z).change (eq z)),?_⟩
    rw [reward_step hi hm]
    refine Eq.trans ?_ (potential_move hi (R := Eq) (fun _ _ t e _ =>
        congrArg (· * t) e) h hp hc)
    apply sum_congr rfl
    intro z _
    rw [← reward_congr (eq z),he]

theorem MaxValue.interleave [Nonempty C] (h : MaxValue w g T) (o : I → J) (a : I → Z) :
    (∃ M, Sequential M univ a ∧ reward o w g M univ a (fun _ => 1) =
      ∏ j, T j (sites o univ j).card 1) ∧
    ∀ M, Sequential M univ a → reward o w g M univ a (fun _ => 1) ≤
      ∏ j, T j (sites o univ j).card 1 :=
  ⟨h.attain o univ a (fun _ => zero_le_one),fun _ hs => h.bound hs (fun _ => zero_le_one)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
