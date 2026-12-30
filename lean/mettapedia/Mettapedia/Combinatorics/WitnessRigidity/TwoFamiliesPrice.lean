import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesSupport

/-!
# The exact worst minimum cost of a subfamily preserving all small transversals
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

theorem reduce (G : Finset (Finset I)) (b : ℕ) :
    ∃ H ⊆ G, Agrees G H b ∧ Irredundant H b := by
  obtain ⟨H,hs,hc,hp⟩ := Priced.private_cover (allowed b)
    (fun _ _ => (0 : ℕ)) G
  refine ⟨H,hs,?_,?_⟩
  · intro B hb
    constructor
    · rintro ⟨A,ha,hd⟩
      obtain ⟨Z,hz,hh,_⟩ := hc A ha B ⟨hb,hd⟩
      exact ⟨Z,hz,hh.2⟩
    rintro ⟨A,ha,hd⟩
    exact ⟨A,hs ha,hd⟩
  intro A ha he
  obtain ⟨B,hb,hu⟩ := hp A ha
  obtain ⟨Z,hz,hd⟩ := (he B hb.1).mp ⟨A,ha,hb.2⟩
  obtain ⟨hn,hz⟩ := mem_erase.mp hz
  exact hn (hu Z hz ⟨hb.1,hd⟩ le_rfl)

theorem Irredundant.forced (h : Irredundant G b) (hs : H ⊆ G) (he : Agrees G H b) :
    H = G := by
  apply Subset.antisymm hs
  intro A ha
  obtain ⟨B,hb,hd,hc⟩ := h.witness ha
  obtain ⟨E,hi,hu⟩ := (he _ hb).mp ⟨A,ha,hd⟩
  by_contra hn
  obtain ⟨i,hx,hx'⟩ := hc E (mem_erase.mpr ⟨fun h => hn (h ▸ hi),hs hi⟩)
  exact disjoint_left.mp hu hx' hx

theorem price_optimal (hb : 2 ≤ b) (hd : cutoff b ≤ b+a) (k r : ℕ) :
    (∀ (I : Type) (G : Finset (Finset I)), (∀ A ∈ G, A.card ≤ a) →
      ∃ H ⊆ G, (core H).card + H.card*k ≤ r ∧ Agrees G H b) ↔
      value b (b+a) k ≤ r := by
  constructor
  · intro h
    obtain ⟨I,G,hi,ha,he⟩ := (price_maximum hb hd k).1
    obtain ⟨H,hs,hc,hg⟩ := h I G ha
    rwa [hi.forced hs hg,he] at hc
  intro hr I G ha
  obtain ⟨H,hs,he,hi⟩ := reduce G b
  exact ⟨H,hs,(hi.price (fun _ hx => ha _ (hs hx)) hb hd k).trans hr,he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
