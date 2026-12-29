import Mettapedia.Combinatorics.WitnessRigidity.PrefixEdit
import Mettapedia.Combinatorics.WitnessRigidity.IsolationEdgeCount
import Mettapedia.Combinatorics.WitnessRigidity.PrefixPolynomial
import Mettapedia.Combinatorics.WitnessRigidity.AdviceLookup

/-!
# Realizing partial labels at a fixed prefix capacity
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

theorem palette_size {q : ℕ} (hq : 0 < q) :
    2 * q ≤ Fintype.card (Letter (height q+1)) ∧ Fintype.card (Letter (height q+1)) ≤ 4 * q := by
  rw [letters,pow_succ]
  have hl : q ≤ 2 ^ height q := Nat.le_pow_clog (by decide) _
  by_cases h : q = 1
  · subst q;decide
  have hn : 1 < q := by omega
  have hu := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have he : 2 ^ height q = 2 ^ (Nat.clog 2 q).pred * 2 := by
    rw [← pow_succ]
    congr 1
    exact (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hn)).symm
  omega

def editSlots (v n t : ℕ) := budget v n (editedRow n t (height n))

theorem edit_template {w : FourSeed Y (Letter (t+1))} {f : Bits Y → Option L}
    (e : Tag Y ↪ Bits R) (d : Bits Y) (he : Edited (four w) f)
    (ht : ∀ i, (T i).card ≤ 100) (hb : editSlots (Fintype.card I) (Fintype.card Y) t ≤ b) :
    ∃ p, Template (blanks T) (dom e b) (sat e b) f d p := by
  have hk : Fintype.card Y ≤ 2 ^ height (Fintype.card Y) := Nat.le_pow_clog (by decide) _
  exact tests_realize e (blanks T) (fun _ : Unit => f) (fun _ i => edited_row hk he (ht i))
    hb () d

theorem edit_for_list [Fintype L] [Nonempty L] [Fintype K]
    (e : Tag Y ↪ Bits R) (F : K → Finset (Bits Y))
    (ht : ∀ i, (T i).card ≤ 100)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height (Fintype.card L)) ≤ b)
    (hk : Fintype.card K * Fintype.card L < 2 ^ Fintype.card Y) :
    ∃ g d p, Template (blanks T) (dom e b) (sat e b) g d p ∧ Spans g F d := by
  obtain ⟨_,d,g,he,hg⟩ := (succinct_iff (palette_size Fintype.card_pos)).mpr hk F
  obtain ⟨p,hp⟩ := edit_template e d he ht hb
  exact ⟨g,d,p,hp,hg⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
