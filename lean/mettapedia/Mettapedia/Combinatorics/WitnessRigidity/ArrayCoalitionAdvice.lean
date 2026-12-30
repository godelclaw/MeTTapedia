import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionAmplify

/-!
# The exact message alphabet for a family even with labelled pair observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {I G : Type} [Fintype I] [Fintype G]


omit [Fintype G] in
theorem Family.fixed (C : Family I G) (a b : G → Bool) :
    joint (C.tests a) = joint (C.tests b) := by
  funext i j
  have ha := (C.valid a).localCounts i
  have hb := (C.valid b).localCounts i
  by_cases hn : i = j
  · subst j
    rw [ha.self,hb.self]
  rw [ha.counts j hn,hb.counts j hn]

omit [Fintype G] in
theorem Family.read (C : Family I G) (a : G → Bool) (i : I) :
    visible (C.tests a) i 2 = C.weight - (if a (C.label i) then 4 else 3) := by
  rw [(C.valid a).profile,curve,Function.comp_apply]
  cases a (C.label i) <;> simp <;> omega

omit [Fintype G] in
theorem Family.separate (C : Family I G) :
    Function.Injective fun a i => visible (C.tests a) i 2 := by
  intro a b he
  funext g
  obtain ⟨i,rfl⟩ := C.onto g
  have h := congrFun he i
  dsimp only at h
  rw [C.read,C.read] at h
  have := (C.valid a).large
  cases h₁ : a (C.label i) <;> cases h₂ : b (C.label i) <;> simp [h₁,h₂] at h ⊢ <;> omega

def Sufficient (C : Family I G) (M : Type) : Prop :=
  ∃ (encode : (G → Bool) → M) (decode : (I → I → ℕ) → M → I → ℕ),
    ∀ a i, decode (joint (C.tests a)) (encode a) i = visible (C.tests a) i 2

theorem sufficient_iff (C : Family I G) (M : Type) [Fintype M] :
    Sufficient C M ↔ 2^Fintype.card G ≤ Fintype.card M := by
  constructor
  · rintro ⟨f,g,h⟩
    have hf : Function.Injective f := by
      intro a b he
      apply C.separate
      funext i
      exact (h a i).symm.trans (by rw [C.fixed a b,he,h])
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf
  intro h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (G → Bool) ≤ Fintype.card M by simpa [Fintype.card_fun] using h)
  refine ⟨e,fun _ m i => visible (C.tests (Function.invFun e m)) i 2,fun a i => ?_⟩
  dsimp only
  rw [Function.leftInverse_invFun e.injective a]

theorem bits (C : Family I G) (b : ℕ) :
    Sufficient C (Fin b → Bool) ↔ Fintype.card G ≤ b := by
  rw [sufficient_iff,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
