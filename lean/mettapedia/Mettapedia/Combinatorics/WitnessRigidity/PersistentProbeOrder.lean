import Mettapedia.Combinatorics.WitnessRigidity.PersistentProbeAverage

/-!
# An exact formula for the probability of one block preceding another
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
open Finset
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {F : ((I → ℕ) → ℝ) → ℝ} {f g : (I → ℕ) → ℝ}


structure Uniform (S : Finset I) (F : ((I → ℕ) → ℝ) → ℝ) : Prop extends Average F where
  blocks : ∀ A ⊆ S, ∀ B ⊆ S, Disjoint A B → F (event A B) = weight A.card B.card

theorem delayed (hi : i ∉ B) (w : I → ℕ) :
    before A B (first i w) ↔ before (A.erase i) B w := by
  constructor
  · intro h a ha b hb
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    simpa [first,hne,show b ≠ i by grind] using h a ha b hb
  intro h a ha b hb
  by_cases hn : a = i
  · simp [first,hn,show b ≠ i by grind]
  simpa [first,hn,show b ≠ i by grind] using h a (mem_erase.mpr ⟨hn,ha⟩) b hb

theorem Uniform.step (h : Uniform (S.erase i) F) (ha : A ⊆ S) (hb : B ⊆ S)
    (hd : Disjoint A B) (hne : A.Nonempty) :
    F (fun w => event A B (first i w)) = reduced A B i := by
  by_cases hi : i ∈ B
  · obtain ⟨a,ha⟩ := hne
    have hh (w : I → ℕ) : ¬ before A B (first i w) := by
      intro hh
      have := hh a ha i hi
      simp [first] at this
    simp [event,hh,h.const,reduced,hi]
  have hs : B ⊆ S.erase i := fun j hj => mem_erase.mpr ⟨fun h => hi (h ▸ hj),hb hj⟩
  have he : (fun w => event A B (first i w)) = event (A.erase i) B := by
    funext w
    simp [event,delayed hi]
  rw [he,h.blocks _ (erase_subset_erase i ha) _ hs (hd.mono_left (erase_subset _ _)),
    reduced,ite_eq_right hi]

theorem uniform (S : Finset I) : ∃ F, Uniform S F := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · subst S
      refine ⟨fun f => f (fun _ => 0),⟨⟨fun _ => rfl,fun _ _ => rfl,fun _ _ h => h _⟩,?_⟩⟩
      intro A ha B _ _
      simp [subset_empty.mp ha,event,before,weight]
    choose! P hp using fun i hi => ih _ (erase_ssubset (s := S) (a := i) hi)
    have hh := average_mix hs (fun i hi => (hp i hi).toAverage)
    refine ⟨_,hh,?_⟩
    intro A ha B hb hd
    rcases A.eq_empty_or_nonempty with he|hne
    · have ht : event ∅ B = fun _ => 1 := by funext w; simp [event,before]
      simp [he,ht,weight,hh.const]
    have hc : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
    rw [mix,sum_congr rfl (fun i hi => (hp i hi).step ha hb hd hne),
      total_reduced ha hb hd hne,mul_div_cancel_left₀ _ hc.ne']

end

end Mettapedia.Combinatorics.WitnessRigidity.PersistentProbe
