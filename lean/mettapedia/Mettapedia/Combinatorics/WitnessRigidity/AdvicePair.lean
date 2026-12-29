import Mettapedia.Combinatorics.WitnessRigidity.LabelEquality
import Mettapedia.Combinatorics.WitnessRigidity.PrefixSmallSets
import Mettapedia.Combinatorics.WitnessRigidity.AdviceEdgeLaw

/-!
# The exact physical boundary for a fixed list and for valid lists
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

variable [Fintype K] {F : K → Finset (Bits Y)} {e : Tag Y ↪ Bits R}

theorem individual (hp : Proper s) (hs : (basis s).Nonempty)
    (ht : ∀ i, (rows s i).card ≤ 100)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height (basis s).card) ≤ b)
    (hk : Fintype.card K * (basis s).card ≤ 2 ^ Fintype.card Y) :
    DirectedFormula s e b F ↔ ¬ Parts F (basis s).card := by
  have : Nonempty ↥(basis s) := nonempty_coe_sort.mpr hs
  rw [← Fintype.card_coe] at hk hb ⊢
  constructor
  · rintro ⟨d,p,_,_,hr,hd⟩ hh
    obtain ⟨g,hg⟩ := hr.spans ⟨_,hp⟩ hd
    exact hh.obstruct _ d (hg.total (Classical.arbitrary _))
  intro hn
  obtain ⟨_,d,g,he,hg⟩ := (LabelCover.equality (palette_size Fintype.card_pos) hk).mpr hn
  obtain ⟨p,h⟩ := edit_template e d he ht hb
  refine ⟨d,p,h.separate,h.promised,?_⟩
  have hu : sat e b ∘ p.bit = canonical s d g := funext (fun x => (h.represents x).2)
  rw [hu,canonical_eq hp]
  exact ⟨principal_support s d g,fun k => d ∈ F k,fun _ _ => principal_decodes hg⟩

theorem pair_formula (hp : Proper s) (hs : 2 ≤ (basis s).card)
    (ht : ∀ i, (rows s i).card ≤ 100)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height (basis s).card) ≤ b)
    (hk : Fintype.card K * (basis s).card ≤ 2 ^ Fintype.card Y)
    (hi : IsolatesSmall F 2) : DirectedFormula s e b F :=
  (individual hp (card_pos.mp (by omega)) ht hb hk).mpr
    (fun h => h.conflict hs (hi.separates le_rfl))

theorem pair_slots {v n t : ℕ} (hv : 0 < v) : finiteSize n 2 ≤ editSlots v n t := by
  have he : editedRow n t (height n) ≤ v * (editedRow n t (height n) + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hv)
  unfold editSlots budget
  unfold editedRow editedSize finiteSize at *
  omega

theorem valid_formula (hp : Proper s) (hs : 2 ≤ (basis s).card)
    (ht : ∀ i, (rows s i).card ≤ 100) (hv : 0 < Fintype.card I)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height (basis s).card) ≤ b)
    (hk : Fintype.card K * (basis s).card ≤ 2 ^ Fintype.card Y)
    (hf : Valid (sat e b) F) : DirectedFormula s e b F :=
  pair_formula hp hs ht hb hk (finite_valid hf ((pair_slots hv).trans hb))

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
