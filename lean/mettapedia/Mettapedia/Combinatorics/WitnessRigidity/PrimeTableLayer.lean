import Mettapedia.Combinatorics.WitnessRigidity.PrimeTableVisits

/-!
# A pointwise count over a window with two independent margins
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
open Finset CrossRead AddressMix AliasGrowth ResidualMemory SkipProgram
open scoped Classical

noncomputable section

variable {I X : Type} [AddCommGroup X] [Fintype I] {C : Code I X} {P : Finset I}
variable {p : ℕ} {x y : Bits I}

variable {Y : Type} [Fintype Y] {U : Finset Y} {a b : Bits Y}
variable {u : Y → Table p X} {ι : X ↪ ZMod p}

variable {Q : Type} {M : Machine (I ⊕ Y) Q} {t s k : ℕ} {v w : Bits (I ⊕ Y)}

variable [NeZero p] [Fintype X]

abbrev Ticket (I Y : Type) (n : ℕ) := Fin n × Bits (I ⊕ Y)

theorem sparse (hm : Wins M = test C ι u) (h : Rich u k) (hz : ∀ i, C.weight i ≠ 0)
    {n : ℕ} (hn : 2*k+n ≤ Fintype.card Y)
    (r : Ticket I Y n → ℕ) (hr : ∀ v, (used M v.2 (r v)).card = k + v.1.val)
    (A : Finset (Ticket I Y n))
    (ha : ∀ v ∈ A, ∀ w ∈ A, after M v.2 (r v) = after M w.2 (r w)) :
    (p-1) * p^2 * A.card ≤ p * 2^Fintype.card Y := by
  by_cases ht : A.Nonempty
  · obtain ⟨v,hv⟩ := ht
    have hu (w : Ticket I Y n) : k + (used M w.2 (r w)).card < Fintype.card Y := by
      rw [hr]
      omega
    have he (z) (hz' : z ∈ A) (w) (hw : w ∈ A) :=
      shared hm h (hu z) (hu w) (ha _ hz' _ hw)
    have hi : Set.InjOn (fun z : Ticket I Y n => z.2) (↑A) := by
      intro z hz' w hw hh
      have hh' : used M z.2 (r z) = used M w.2 (r w) := by simp only [used,he z hz' w hw]
      have ht' := congrArg Finset.card hh'
      rw [hr,hr] at ht'
      exact Prod.ext (Fin.ext (Nat.add_left_cancel ht')) hh
    rw [← card_image_of_injOn hi]
    have hs := (h.spread (used M v.2 (r v))ᶜ (by rw [card_compl];have := hu v;omega)).onto
    apply PrimeTable.mass (ι := ι) (P := first M v.2 (r v)) (x := v.2 ∘ Sum.inl)
      (a := v.2 ∘ Sum.inr) h.large hz hs (h.spread _ (by rw [hr];omega))
    intro w hw
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hw
    exact same_answer hm (ha _ hv _ hz') (he v hv z hz')
  simp [not_nonempty_iff_eq_empty.mp ht]

theorem layers (hm : Wins M = test C ι u) (hf : Free M)
    (h : Rich u k) (hz : ∀ i, C.weight i ≠ 0) {n : ℕ} (hn : 2*k+n ≤ Fintype.card Y) :
    (p-1) * p^2 * Fintype.card (Ticket I Y n) ≤
      Fintype.card (bank M) * (p * 2^Fintype.card Y) := by
  have he (v : Ticket I Y n) : ∃ t, (used M v.2 t).card = k + v.1.val :=
    passes hm hf h _ (by omega)
  choose r hr using he
  let tag (v : Ticket I Y n) : bank M := ⟨after M v.2 (r v),mem_bank ..⟩
  have cost (f : bank M) :
      (p-1) * p^2 * (univ.filter fun v => tag v = f).card ≤ p * 2^Fintype.card Y := by
    apply sparse hm h hz hn r hr
    intro v hv w hw
    exact congrArg Subtype.val ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  rw [← card_univ,card_eq_sum_card_fiberwise (f := tag) (t := univ)
    (fun _ _ => mem_univ _),mul_sum]
  apply le_trans (sum_le_sum (fun v _ => cost v))
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.PrimeTable
