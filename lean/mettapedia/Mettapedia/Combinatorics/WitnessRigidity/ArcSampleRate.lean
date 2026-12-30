import Mettapedia.Combinatorics.WitnessRigidity.ArcSampleProbe

/-!
# The exact error count and a dimension-independent query bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArcSample
open Finset CrossRead SkipLaw RereadGap FiniteCoupling Isolation
open scoped Classical

noncomputable section

variable {I K : Type*} [Fintype I] {G : I → I → Prop} {x y : Bits I}
variable {F : K → Finset (Bits I)} {m n : ℕ}


def mistakes (G : I → I → Prop) (n : ℕ) (F : K → Finset (Bits I)) (x : Bits I) :=
  univ.filter fun w : Draws G n =>
    ¬Success (solution G x) (columns G F) (output K x (scan w))

theorem mem_mistakes {w : Draws G n} :
    w ∈ mistakes G n F x ↔ ¬Allowed G x ∧ ∀ j, (w j).val ∉ conflicts G x := by
  simp only [mistakes,mem_filter,mem_univ,true_and,failure]

theorem exact_failures (G : I → I → Prop) (n : ℕ) (F : K → Finset (Bits I)) (x : Bits I) :
    (mistakes G n F x).card =
      if Allowed G x then 0 else (arcs G \ conflicts G x).card^n := by
  split
  · next hx => simp [eq_empty_iff_forall_notMem,mem_mistakes,hx]
  next hx =>
    let U := arcs G \ conflicts G x
    let V := mistakes G n F x
    let f (w : ↥V) (j : Fin n) : ↥U :=
      ⟨(w.val j).val,mem_sdiff.mpr ⟨(w.val j).property,(mem_mistakes.mp w.property).2 j⟩⟩
    let g (u : Fin n → ↥U) : ↥V :=
      ⟨fun j => ⟨(u j).val,(mem_sdiff.mp (u j).property).1⟩,
        mem_mistakes.mpr ⟨hx,fun j => (mem_sdiff.mp (u j).property).2⟩⟩
    let e : ↥V ≃ (Fin n → ↥U) := ⟨f,g,fun _ => rfl,fun _ => rfl⟩
    simpa only [V,U,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
      Fintype.card_congr e

theorem draws_card (G : I → I → Prop) (n : ℕ) :
    Fintype.card (Draws G n) = (arcs G).card^n := by
  simp only [Draws,Arc,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]

theorem rate (hd : (arcs G).card ≤ 100 * Fintype.card I)
    (n : ℕ) (F : K → Finset (Bits I)) (x : Bits I) :
    400^n * (mistakes G n F x).card ≤ 397^n * Fintype.card (Draws G n) := by
  rw [exact_failures,draws_card]
  split
  · simp
  next hx =>
    have h : conflicts G x ⊆ arcs G := by
      intro a ha
      exact mem_arcs.mpr (mem_filter.mp ha).2.1
    rw [← mul_pow,← mul_pow]
    apply Nat.pow_le_pow_left
    have := card_sdiff_add_card_eq_card h
    unfold Allowed at hx
    omega

theorem bounded (hd : (arcs G).card ≤ 100 * Fintype.card I)
    (F : K → Finset (Bits I)) (x : Bits I) :
    3 * (mistakes G 150 F x).card ≤ Fintype.card (Draws G 150) := by
  have he : 3 * 397^150 ≤ (400:ℕ)^150 := by decide
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < (397:ℕ)^150)
  rw [← mul_assoc,mul_comm (397^150) 3]
  exact (Nat.mul_le_mul_right _ he).trans (rate hd 150 F x)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArcSample
