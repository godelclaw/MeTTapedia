import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandPacked

/-!
# A finite repair theorem for one band of weights
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}

variable {f : I → ℕ} {P : Finset ℕ}

variable {D : Finset (Fin b × Fin b)} {z : I → Fin b × Fin b}


structure Window (V : Finset (Finset I)) (G : Finset I) (d t : ℕ) : Prop where
  lower : ∀ i ∈ G, d ≤ (column V i).card
  upper : ∀ i ∈ G, (column V i).card < d+t

theorem Window.mono (h : Window V G d t) (hs : H ⊆ G) : Window V H d t :=
  ⟨fun i hi => h.lower i (hs hi),fun i hi => h.upper i (hs hi)⟩

theorem Window.labels (h : Window V G d (b^2)) (hb : 0 < b) (hv : Recognizes V u) :
    ∃ z : I → Fin b × Fin b, Proper V G z := by
  let e : Fin (b^2) ≃ Fin b × Fin b := Fintype.equivOfCardEq (by simp [pow_two])
  let g (i : I) := (column V i).card - d
  let z (i : I) : Fin (b^2) := ⟨g i % b^2,Nat.mod_lt _ (by positivity)⟩
  have he (i) (hi : i ∈ G) : (z i).val = (column V i).card - d := by
    have := h.upper i hi
    have := h.lower i hi
    exact Nat.mod_eq_of_lt (by unfold g; omega)
  refine ⟨fun i => e (z i),?_⟩
  intro i hi j hj hd hh
  have hc := congrArg Fin.val (e.injective hh)
  rw [he i hi,he j hj] at hc
  have := hv.rank_lt hd
  have := h.lower i hi
  omega

theorem band (h : Window V G d (b^2)) (hv : Recognizes V u)
    (hb : 2 ≤ b) (hu : b ≤ u) (hn : G.card ≤ b^2*u)
    (hh : ∀ i ∈ G, 4*((b*b^2)^2)^2 ≤ (column V i).card) :
    ∃ H ⊆ G, b*(G \ H).card ≤ 2*G.card ∧
      ∃ A, Partial V H u A ∧ A.card ≤ price b u G.card + 20*b := by
  have hw (x : ↥V) : degree G (column V) x ≤ u :=
    (degree_le (T := x.val) (fun _ hi => column_mem.mp hi)).trans (hv.small _ x.property)
  obtain ⟨H,hs,hc,f,hf⟩ := partition hw (by omega) (by positivity) (by omega) hn hh
  obtain ⟨z,hz⟩ := (h.mono hs).labels (by omega) hv
  have hi : Internal H V f := by
    intro i hi j hj hd
    apply hf.coherent i hi j hj hd.2
    have := h.lower i (hs hi)
    have := h.upper j (hs hj)
    omega
  obtain ⟨A,ha,hk⟩ := packed hb hu ((card_le_card hs).trans hn) hi hz hf.bound
  exact ⟨H,hs,hc,A,ha,hk.trans (Nat.add_le_add_right (price_mono hn (card_le_card hs)) _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
