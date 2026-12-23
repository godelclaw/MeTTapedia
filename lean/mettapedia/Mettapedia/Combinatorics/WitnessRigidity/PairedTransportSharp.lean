import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportRounding

/-!
# Uniform tests of size kr+1 attain the exact bound on large local forests
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {I X : Type*} [Fintype I] [Fintype X] {σ : Palette I X}

theorem exact_upper (hk : 1 < Fintype.card I) {r : ℕ}
    (h : LocalForest left (right σ) (Fintype.card I * size (Fintype.card I) r))
    {s t : Finset (Bool × X)} (hs : s.card = size (Fintype.card I) r) (ht : s.card = t.card) :
    (size (Fintype.card I) r : ℝ) * saving (views σ) (uniform s) (uniform t) ≤
      numerator (Fintype.card I) r := by
  let _ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  have hn : 0 < size (Fintype.card I) r := Nat.succ_pos _
  have hp := card_pos.mp (hs ▸ hn : 0 < s.card)
  have hq := card_pos.mp (ht ▸ card_pos.mpr hp : 0 < t.card)
  apply round_down
  · exact common_bound hn h (uniform_law hp) (uniform_law hq)
      (by rw [live_uniform,live_uniform,ht,← hs,ht,min_self])
  rw [← hs]
  exact grid (c := views σ) (fun _ => integral_miss _ _) hp ht

theorem enough (hk : 1 < Fintype.card I) [Nonempty X] {m : ℕ}
    (hn : 0 < m) (h : LocalForest left (right σ) (Fintype.card I * (2*m))) :
    m ≤ Fintype.card X := by
  let _ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
  by_contra! hsmall
  have hm : 0 < 2*m := by omega
  have hh := common_bound hm h (side_law false) (side_law true)
    (min_le_of_left_le (Finset.card_le_univ _ |>.trans (by
      rw [Fintype.card_prod,Fintype.card_bool]; omega)))
  rw [exact_full h (by nlinarith) hk] at hh
  have hpos : (0:ℝ) < Fintype.card I - 1 := sub_pos.mpr (by exact_mod_cast hk)
  rw [mul_comm] at hh
  have hb := le_of_mul_le_mul_left hh hpos
  have ht : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hk
  linarith [show (0:ℝ) < 1 / (↑(2*m) : ℝ) by positivity]

theorem fixed_size (I : Type) [Fintype I] (hk : 1 < Fintype.card I) {r : ℕ} (hr : 0 < r) :
    ∃ (X : Type) (_ : Fintype X) (σ : Palette I X),
      saving (views σ) (side X false) (side X true) = (Fintype.card I : ℝ) - 1 ∧
      (∃ s t : Finset (Bool × X), s.card = size (Fintype.card I) r ∧ s.card = t.card ∧
        (size (Fintype.card I) r : ℝ) * saving (views σ) (uniform s) (uniform t) =
          numerator (Fintype.card I) r) ∧
      ∀ s t : Finset (Bool × X), s.card = size (Fintype.card I) r → s.card = t.card →
        (size (Fintype.card I) r : ℝ) * saving (views σ) (uniform s) (uniform t) ≤
          numerator (Fintype.card I) r := by
  let m := budget (Fintype.card I) r
  have hb : size (Fintype.card I) r ≤ m := le_max_left _ _
  have hn : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) hb
  obtain ⟨X,hX,hx,σ,h⟩ := arbitrarily_high I (Fintype.card I * (2*m))
  have hl : 2 ≤ Fintype.card I * (2*m) := by nlinarith
  have hi : Simple σ := fun x i j he => distinct h hl x i j he
  have hu {s t : Finset (Bool × X)} := exact_upper (s := s) (t := t) (r := r) (σ := σ) hk (fun s he =>
    h s (he.trans (Nat.mul_le_mul_left _ (by omega))))
  obtain ⟨s,t,hs,ht,hd⟩ := large hi hk hr (enough hk hn h)
  exact ⟨X,hX,σ,exact_full h hl hk,⟨s,t,hs,ht,le_antisymm (hu hs ht) hd⟩,
    fun _ _ he he' => hu he he'⟩

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
