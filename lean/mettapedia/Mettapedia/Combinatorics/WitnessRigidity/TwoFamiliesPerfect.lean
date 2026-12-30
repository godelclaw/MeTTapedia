import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesAmbient

/-!
# Every width budget admits a strict improvement over term deletion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {c q l v : ℕ}

theorem ordered_rows (hu : b+a ≤ U.card) (hs : ∀ E ∈ G, E ⊆ U)
    (hw : ∀ E ∈ G, E.card ≤ a) (hi : Irredundant G b) :
    ∃ (R : Finset (Finset I)) (C : Finset I → Finset I),
      Rows R C b (b+a) ∧ R.image C = G := by
  have hh (E) (he : E ∈ G) :
      ∃ X : Finset I, X.card = b ∧ Disjoint X E ∧ Cover (G.erase E) X := by
    obtain ⟨B,hb,hd,hc⟩ := hi.witness he
    obtain ⟨X,hx,hb',hd'⟩ := extend_test hu (hw _ he) hb hd.symm
    refine ⟨_,(mem_powersetCard.mp hx).2,hd',?_⟩
    intro T ht
    obtain ⟨i,hi,hi'⟩ := hc T ht
    exact ⟨_,hb' (mem_inter.mpr ⟨hi,hs T (mem_erase.mp ht).2 hi'⟩),hi'⟩
  choose! F hf hd hc using hh
  exact PairGround.index (F := F)
    ⟨hd,fun E he T ht hn => hc _ he _ (mem_erase.mpr ⟨hn.symm,ht⟩)⟩ hf hw

theorem perfect (hu : b+a ≤ U.card) (hs : ∀ E ∈ G, E ⊆ U)
    (hw : ∀ E ∈ G, E.card ≤ a) (hb : 0 < b) (ha : 4*(b+1) ≤ b+a) (c : ℕ) :
    ∃ H, Agrees G H b ∧
      2*scaleCost b a*H.card + (b+a).choose b ≤ 2*scaleCost b a*(b+a).choose b ∧
      ∀ E ∈ H, E.card ≤ a+c := by
  obtain ⟨S,hs',he,hi⟩ := reduce G b
  obtain ⟨R,C,h,rfl⟩ := ordered_rows hu
    (fun _ hx => hs _ (hs' hx)) (fun _ hx => hw _ (hs' hx)) hi
  obtain ⟨H,hh,hc⟩ := iterate h hb ha (by omega : 1 ≤ a) (by simp : b*(1-1) ≤ c)
  refine ⟨_,fun B hB => (he B hB).trans (hh.agrees B hB),?_,hh.width⟩
  linarith [Nat.mul_le_mul_left (scaleCost b a) h.count]

theorem universal_of_count {p q : ℕ} (hp : 0 < p) (h : ∀ (I : Type) (U : Finset I)
    (G : Finset (Finset I)), b+a ≤ U.card → (∀ E ∈ G, E ⊆ U) →
    (∀ E ∈ G, E.card ≤ a) →
    ∃ H, Agrees G H b ∧ p*H.card+q ≤ p*(b+a).choose b ∧ ∀ E ∈ H, E.card ≤ a+c) :
    ∃ r, Universal a b c r ∧ p*r+q ≤ p*(b+a).choose b := by
  let z := p*(b+a).choose b
  have hq : q ≤ z := by
    obtain ⟨H,_,hh,_⟩ := h (Fin (b+a)) univ ∅ (by simp) (by simp) (by simp)
    exact (Nat.le_add_left ..).trans hh
  refine ⟨(z-q)/p,ambient _ ?_,?_⟩
  · intro I U G hu hs hw
    obtain ⟨H,he,hc,hw'⟩ := h _ _ _ hu hs hw
    refine ⟨_,he,(Nat.le_div_iff_mul_le hp).mpr ?_,hw'⟩
    rw [mul_comm]
    exact Nat.le_sub_of_add_le hc
  change p*((z-q)/p)+q ≤ z
  have := Nat.div_mul_le_self (z-q) p
  rw [mul_comm] at this
  omega

theorem scale_pos (b a : ℕ) : 0 < scaleCost b a := by
  unfold scaleCost factor
  positivity

theorem perfect_bound (hb : 0 < b) (ha : 4*(b+1) ≤ b+a) (c : ℕ) :
    ∃ r, Universal a b c r ∧
      2*scaleCost b a*r + (b+a).choose b ≤ 2*scaleCost b a*(b+a).choose b :=
  universal_of_count (Nat.mul_pos (by decide : 0 < 2) (scale_pos ..))
    (fun _ _ _ hu hs hw => perfect hu hs hw hb ha c)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
