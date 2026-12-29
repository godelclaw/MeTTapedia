import Mettapedia.Combinatorics.WitnessRigidity.AdviceInterval
import Mettapedia.Combinatorics.WitnessRigidity.IsolationLargeColumns

/-!
# Validity beyond the threshold for arbitrary lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

variable [Fintype K] {F : K → Finset (Bits Y)} {e : Tag Y ↪ Bits R}
variable {u r a n q : ℕ}

/-- The parameter r counts bits per group of four tested points. -/
def Room (k q n u r : ℕ) :=
  32 ≤ 2^n ∧ 2 * (k*q) ≤ 3 * 2^n ∧ 16 * (u * 2^r) ≤ 2^n ∧
  6 * (k*q) < 6 * 2^n + (r*u)*q

theorem Room.mono {l p : ℕ} (h : Room k q n u r)
    (hl : l ≤ k) (hp : p ≤ q) : Room l p n u r := by
  obtain ⟨hy,hk,hr,hc⟩ := h
  have hh := Nat.mul_le_mul hl hp
  refine ⟨hy,by omega,hr,?_⟩
  have h1 := Nat.mul_le_mul_right p hl
  by_cases hu : 6*k ≤ r*u
  · have hu' := Nat.mul_le_mul_right p hu
    rw [mul_assoc] at hu'
    omega
  have he := Nat.mul_le_mul (le_of_not_ge hu) (Nat.le_refl (q-p))
  rw [Nat.mul_sub,Nat.mul_sub,mul_assoc (6:ℕ),mul_assoc (6:ℕ)] at he
  have ha := Nat.mul_le_mul_left k hp
  have hb := Nat.mul_le_mul_left (r*u) hp
  omega

theorem selective_formula (hp : Proper s) (hs : 16 ≤ (basis s).card)
    (ht : ∀ i, (rows s i).card ≤ 100)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height (basis s).card) ≤ b)
    (h : Room (Fintype.card K) (basis s).card (Fintype.card Y) u r)
    (hi : IsolatesSmall F a) (hu : 4*u ≤ a) : DirectedFormula s e b F := by
  have : Nonempty ↥(basis s) := nonempty_coe_sort.mpr (card_pos.mp (by omega))
  rw [← Fintype.card_coe] at hs hb h
  have he : Fintype.card (Bits Y) = 2^Fintype.card Y := by simp [Bits]
  unfold Room at h
  rw [← he] at h
  obtain ⟨hy,hk,hr,hc⟩ := h
  obtain ⟨d,hd⟩ := hi.discount hu hs hy hk hr hc
  obtain ⟨_,g,hg,hf⟩ := hd.four_piece (palette_size Fintype.card_pos)
  obtain ⟨p,h⟩ := edit_template e d hg ht hb
  refine ⟨d,p,h.separate,h.promised,?_⟩
  have hh : sat e b ∘ p.bit = canonical s d g := funext (fun x => (h.represents x).2)
  rw [hh,canonical_eq hp]
  exact ⟨principal_support s d g,fun k => d ∈ F k,fun _ _ => principal_decodes hf⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
