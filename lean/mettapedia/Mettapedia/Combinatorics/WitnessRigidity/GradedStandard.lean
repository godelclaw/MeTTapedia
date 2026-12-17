import Mettapedia.Combinatorics.WitnessRigidity.GradedOrder

/-!
# Standard monomials with free readings

The set of standard monomials on a finite domain is finite even if
some readings cost zero. At each budget level the surviving monomials
span the observation space. In a subsystem they remain independent
modulo the cheaper global observations.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

variable {I X K : Type*} [Field K] [Fintype I] [LinearOrder I] [Fintype X]
  {v : I → X → K} {c : (I →₀ ℕ) →+ ℕ}
  {S : Finset (I →₀ ℕ)} {A : Finset I} {d : ℕ}

theorem count {W U : Submodule K (X → K)}
    (le : W ≤ U) (st : ∀ a ∈ S, Standard v c a)
    (lo : ∀ a ∈ S, W ≤ prior v c a) (hi : ∀ a ∈ S, word v a ∈ U) :
    finrank K W + #S ≤ finrank K U := by
  classical
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simpa [h] using Submodule.finrank_mono le
    obtain ⟨a,ma,mx⟩ := S.exists_max_image (key c) h
    let V := U ⊓ prior v c a
    have lt : V < U := lt_of_le_not_ge inf_le_left
      (fun h => st a ma (show word v a ∈ V from h (hi _ ma)).2)
    have sub := erase_subset a S
    have l := ih _ (erase_ssubset ma) (U := V) (le_inf le (lo a ma))
      (fun b hb => st _ (sub hb)) (fun b hb => lo _ (sub hb)) (by
        intro b hb
        have key_lt := lt_of_le_of_ne (mx b (sub hb)) (fun eq =>
          (mem_erase.mp hb).1 (key_inj c eq))
        exact ⟨hi _ (sub hb),Submodule.subset_span ⟨b,key_lt,rfl⟩⟩)
    have := Submodule.finrank_lt_finrank_of_lt lt
    rw [← card_erase_add_one ma,← add_assoc]
    exact lt_of_le_of_lt l this

theorem finite_standard (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) :
    {a | Standard v c a}.Finite := by
  by_contra h
  obtain ⟨T,ht,t⟩ := Set.Infinite.exists_subset_card_eq h (Fintype.card X+1)
  have cut := count (c := c) (v := v) (S := T) (W := ⊥) (U := ⊤)
    bot_le (fun _ m => ht m) (fun _ _ => bot_le) (fun _ _ => Submodule.mem_top)
  rw [finrank_top,finrank_pi,t] at cut
  omega

noncomputable def standard (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (d : ℕ) :=
  (finite_standard v c).toFinset.filter (fun a => c a ≤ d)

@[simp] theorem mem_standard {a : I →₀ ℕ} :
    a ∈ standard v c d ↔ Standard v c a ∧ c a ≤ d := by
  simp [standard]

theorem standard_rank (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (d : ℕ) :
    finrank K (space v c univ d) = #(standard v c d) := by
  apply le_antisymm
  · let m (a : standard v c d) := word v a.val
    let U := Submodule.span K (Set.range m)
    have all (a : I →₀ ℕ) (low : c a ≤ d) : word v a ∈ U := by
      induction a using (InvImage.wf (key c) wellFounded_lt).induction with
      | h a ih =>
        by_cases s : Standard v c a
        · exact Submodule.subset_span ⟨⟨a,mem_standard.mpr ⟨s,low⟩⟩,rfl⟩
        have sub : prior v c a ≤ U := by
          apply Submodule.span_le.mpr
          rintro _ ⟨b,hb,rfl⟩
          exact ih b hb ((Prod.Lex.monotone_fst (key c b) (key c a) (le_of_lt hb)).trans low)
        exact sub (not_not.mp s)
    have contained : space v c univ d ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      exact all a ha.2
    exact (Submodule.finrank_mono contained).trans
      ((finrank_range_le_card m).trans_eq (Fintype.card_coe _))
  have cut := count (v := v) (c := c) (S := standard v c d) (W := ⊥)
    (U := space v c univ d) bot_le (fun _ m => (mem_standard.mp m).1)
    (fun _ _ => bot_le) (fun a m =>
      Submodule.subset_span ⟨a,⟨subset_univ _,(mem_standard.mp m).2⟩,rfl⟩)
  exact (Nat.le_add_left _ _).trans cut

theorem level_count (st : ∀ a ∈ S, Standard v c a)
    (sub : ∀ a ∈ S, a.support ⊆ A) (cost : ∀ a ∈ S, c a = d) :
    #S ≤ gain v c A d := by
  have cut := count (W := cheaper v c d) (U := space v c A d ⊔ cheaper v c d)
    le_sup_right st (fun a m => by rw [← cost a m]; exact cheap_prior a)
    (fun a m => Submodule.mem_sup_left (Submodule.subset_span
      ⟨a,⟨sub a m,(cost a m).le⟩,rfl⟩))
  unfold gain
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Graded
