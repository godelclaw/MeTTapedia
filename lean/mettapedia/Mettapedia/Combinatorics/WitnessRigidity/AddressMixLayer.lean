import Mettapedia.Combinatorics.WitnessRigidity.AddressMixVisits

/-!
# The state count can be added over all central layers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead ResidualMemory SkipProgram AliasGrowth
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] {P : Finset I} {x y : Bits I}

variable {Y : Type} [Fintype I] [Fintype Y] {U : Finset Y} {C : Code I X}
variable {u : Y → Batch X} {d : ℕ} {a b : Bits Y}

variable {Q : Type} {M : Machine (I ⊕ Y) Q} {t s : ℕ} {v w : Bits (I ⊕ Y)}

variable [Nontrivial X] [Module 𝔽 X] [Fintype X]

abbrev Ticket (I Y : Type) (d : ℕ) := Fin (25*d+1) × Bits (I ⊕ Y)

theorem sparse (hm : Wins M = test C u) (h : Balanced u d) (hd : 0 < d)
    (r : Ticket I Y d → ℕ) (hr : ∀ v, (used M v.2 (r v)).card = 175*d + v.1.val)
    (A : Finset (Ticket I Y d))
    (ha : ∀ v ∈ A, ∀ w ∈ A, after M v.2 (r v) = after M w.2 (r w)) :
    A.card * Fintype.card X ≤ 2 * 2^Fintype.card Y := by
  by_cases hn : A.Nonempty
  · obtain ⟨v,hv⟩ := hn
    have hu (w : Ticket I Y d) : (used M w.2 (r w)).card ≤ 200*d := by
      rw [hr]
      omega
    have he (z) (hz : z ∈ A) (w) (hw : w ∈ A) :=
      shared hm h hd (hu z) (hu w) (ha _ hz _ hw)
    have hi : Set.InjOn (fun z : Ticket I Y d => z.2) (↑A) := by
      intro z hz w hw hh
      have hh' : used M z.2 (r z) = used M w.2 (r w) := by simp only [used,he z hz w hw]
      have ht := congrArg Finset.card hh'
      rw [hr,hr] at ht
      exact Prod.ext (Fin.ext (Nat.add_left_cancel ht)) hh
    rw [← card_image_of_injOn hi]
    apply mass (C := C) (P := first M v.2 (r v)) (x := v.2 ∘ Sum.inl) (a := v.2 ∘ Sum.inr)
      h hd (enough h (hu v)) (by rw [hr];omega)
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact same_answer hm (ha _ hv _ hz) (he v hv z hz)
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem layers (hm : Wins M = test C u) (hf : Free M) (h : Balanced u d) (hd : 0 < d) :
    Fintype.card (Ticket I Y d) * Fintype.card X ≤
      Fintype.card (bank M) * (2 * 2^Fintype.card Y) := by
  have he (v : Ticket I Y d) : ∃ t, (used M v.2 t).card = 175*d + v.1.val :=
    passes hm hf h hd _ (by omega)
  choose r hr using he
  let tag (v : Ticket I Y d) : bank M := ⟨after M v.2 (r v),mem_bank ..⟩
  have cost (f : bank M) :
      (univ.filter fun v => tag v = f).card * Fintype.card X ≤ 2 * 2^Fintype.card Y := by
    apply sparse hm h hd r hr
    intro v hv w hw
    exact congrArg Subtype.val ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  rw [← card_univ,card_eq_sum_card_fiberwise (f := tag) (t := univ)
    (fun _ _ => mem_univ _),sum_mul]
  apply le_trans (sum_le_sum (fun v _ => cost v))
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
