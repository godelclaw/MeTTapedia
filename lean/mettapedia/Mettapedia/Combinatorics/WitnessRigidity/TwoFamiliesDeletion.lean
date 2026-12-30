import Mettapedia.Combinatorics.WitnessRigidity.PairGroundCritical
import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesMenu

/-!
# The sharp term-deletion bound for monotone DNF under a zero budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

/-- The input is described by the sites assigned zero. -/
def DNF (G : Finset (Finset I)) (B : Finset I) := ∃ A ∈ G, Disjoint A B

def Agrees (G H : Finset (Finset I)) (b : ℕ) :=
  ∀ B : Finset I, B.card ≤ b → (DNF G B ↔ DNF H B)

theorem deletion (ha : ∀ A ∈ G, A.card ≤ a) (b : ℕ) :
    ∃ H ⊆ G, H.card ≤ (a+b).choose a ∧ Agrees G H b := by
  obtain ⟨H,hs,hc,he⟩ := weighted ha b (fun _ => (0 : ℕ))
  exact ⟨H,hs,hc,fun B hb => by simpa [DNF] using he B hb 0⟩

theorem essential (hu : U.card = a+b) (hh : H ⊆ U.powersetCard a)
    (he : Agrees (U.powersetCard a) H b) : H = U.powersetCard a := by
  apply Subset.antisymm hh
  intro A ha
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  have hb : (U \ A).card ≤ b := by rw [card_sdiff_of_subset hs]; omega
  have hg : DNF (U.powersetCard a) (U \ A) :=
    ⟨_,ha,disjoint_left.mpr fun _ hi hx => (mem_sdiff.mp hx).2 hi⟩
  obtain ⟨Z,hz,hd⟩ := (he _ hb).mp hg
  exact unique ha (hh hz) hd ▸ hz

theorem deletion_optimal (a b r : ℕ) :
    (∀ (I : Type) (G : Finset (Finset I)), (∀ A ∈ G, A.card ≤ a) →
      ∃ H ⊆ G, H.card ≤ r ∧ Agrees G H b) ↔ (a+b).choose a ≤ r := by
  constructor
  · intro h
    let U : Finset (Fin (a+b)) := univ
    have hu : U.card = a+b := by simp [U]
    obtain ⟨H,hh,hc,he⟩ := h _ (U.powersetCard a) fun _ ha =>
      (mem_powersetCard.mp ha).2.le
    rwa [essential hu hh he,card_powersetCard,hu] at hc
  intro hr I G h
  obtain ⟨H,hs,hc,he⟩ := deletion h b
  exact ⟨H,hs,hc.trans hr,he⟩

theorem dnf_iff : DNF G B ↔ ¬PairGround.Cover G B := by
  constructor
  · rintro ⟨A,ha,hd⟩ hc
    obtain ⟨i,hi,hi'⟩ := hc _ ha
    exact disjoint_left.mp hd hi' hi
  intro hn
  by_contra he
  apply hn
  intro A ha
  by_contra hg
  exact he ⟨_,ha,disjoint_right.mpr fun i hi hi' => hg ⟨i,hi,hi'⟩⟩

theorem same_transversals : Agrees G H b ↔
    ∀ B : Finset I, B.card ≤ b → (PairGround.Cover G B ↔ PairGround.Cover H B) := by
  simp only [Agrees,dnf_iff,not_iff_not]

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
