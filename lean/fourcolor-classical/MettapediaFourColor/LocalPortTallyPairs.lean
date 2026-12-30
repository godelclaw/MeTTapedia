import MettapediaFourColor.LocalPortTallySlice

/-!
# Pairing the selected hidden components
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x i j : W} {p q : W → Ink}
  {a b c d e : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)}

variable [Fintype W]

variable [G.LocallyFinite] {R : Data G}

variable {f t : Ink} {n : ℕ}

theorem even_count (l : Law G R x z S) (a b c d t : Ink) (n : ℕ) (ne : e ≠ f) :
    2 ∣ ∑ p ∈ slice G x S z a b c d t n, hidden G x p e f := by
  let A := slice G x S z a b c d t n
  let U := A.sigma (fun p => away G x (sites x p e f))
  suffices even : 2 ∣ U.card by
    rw [Finset.card_sigma] at even
    exact even
  let g : (Σ _ : W → Ink, Set W) → (Σ _ : W → Ink, Set W) :=
    fun u => ⟨trade u.1 e f u.2,u.2⟩
  have paired : ∑ _ ∈ U, (1 : F2) = 0 := by
    apply Finset.sum_involution (fun y _ => g y)
    · intros
      rfl
    · rintro ⟨p,C⟩ h _ eq
      have u := (Finset.mem_sigma.mp h).2
      exact changes (Finset.mem_filter.mp u).1 ne (congrArg Sigma.fst eq)
    · rintro ⟨p,C⟩ h
      obtain ⟨hp,off⟩ := Finset.mem_sigma.mp h
      refine Finset.mem_sigma.mpr ⟨internal l hp off ne,?_⟩
      change C ∈ away G x (sites x (trade p e f C) e f)
      rw [trade_pair]
      exact off
    · rintro ⟨p,C⟩ _
      simp [g,reset]
  rw [← ZMod.natCast_eq_zero_iff]
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using paired

/-- Count the pairs of a field and one of its hidden two-colour
components. Each of the six sums is even by switching that very
component. In the odd-sign slice each field occurs an odd number of times. -/
theorem one_even (l : Law G R x z S) (m : Names a b c d) (t : Ink) :
    2 ∣ (slice G x S z a b c d t 1).card := by
  let A := slice G x S z a b c d t 1
  have k : 2 ∣ ∑ p ∈ A, shadow G x p a b c d := by
    simp only [A,shadow,Finset.sum_add_distrib]
    have h := fun {e f : Ink} (ne : e ≠ f) => even_count l a b c d t 1 ne
    exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (h m.ab) (h m.ac)) (h m.ad))
      (h m.bc)) (h m.bd)) (h m.cd)
  have f : ∑ p ∈ A, (shadow G x p a b c d : F2) = ∑ _ ∈ A, (1 : F2) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨h,_,r,u⟩ := mem_slice.mp hp
    have e := (parity l h r).read.trans u
    exact (show ∀ n : ℕ, n % 2 = 1 → (n : F2) = 1 from by
      intro n hn
      rw [← ZMod.natCast_mod n 2,hn,Nat.cast_one]) _ e
  rw [← ZMod.natCast_eq_zero_iff] at k ⊢
  simp only [Nat.cast_sum] at k
  rw [f,Finset.sum_const,nsmul_eq_mul,mul_one] at k
  exact k

end
end FourColor.Augment.Local.Port.Vertex.Tally
