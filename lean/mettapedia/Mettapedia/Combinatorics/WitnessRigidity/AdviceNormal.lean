import Mettapedia.Combinatorics.WitnessRigidity.AdviceEdits

/-!
# Sharp witness capacity for physical encodings with directed supports
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw SkipTrace SkipProgram PercentRead ProbeProjection ProbeProjection.Rows Isolation LabelCover PrefixFormula PrefixFormula.Scale
open scoped Classical

noncomputable section

variable {I : Type} {Y R K L : Type*} [Fintype I] [Fintype Y] [Fintype R]
variable {s : Finset (Bits I)} {T : I → Finset L} {b k t : ℕ}

def DirectedFormula (s : Finset (Bits I)) (e : Tag Y ↪ Bits R) (b : ℕ)
    (F : K → Finset (Bits Y)) :=
  ∃ (d : Bits Y) (p : Wiring I (Address b R)), p.Separate univ ∧
    (∀ x, Promise (dom e b) (sat e b) (p.bit x)) ∧
    Supported s (sat e b ∘ p.bit) d ∧ Determines s (sat e b ∘ p.bit) F

theorem directed_prefix [Fintype K] (hp : Proper s) (hs : (basis s).Nonempty)
    (ht : ∀ i, (rows s i).card ≤ 100) (e : Tag Y ↪ Bits R)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height (basis s).card) ≤ b) :
    (∀ F : K → Finset (Bits Y), DirectedFormula s e b F) ↔
      Fintype.card K * (basis s).card < 2 ^ Fintype.card Y := by
  constructor
  · intro h
    rw [← show Fintype.card (Bits Y) = 2 ^ Fintype.card Y by simp [Bits]]
    apply (directed_capacity ⟨_,hp⟩ hs).mp
    intro F
    obtain ⟨d,p,_,_,he⟩ := h F
    exact ⟨d,_,he⟩
  intro hk F
  have : Nonempty ↥(basis s) := nonempty_coe_sort.mpr hs
  rw [← Fintype.card_coe] at hk hb
  obtain ⟨g,d,p,h,hg⟩ := edit_for_list e F ht hb hk
  refine ⟨d,p,h.separate,h.promised,?_⟩
  have he : sat e b ∘ p.bit = canonical s d g := funext (fun x => (h.represents x).2)
  rw [he,canonical_eq hp]
  exact ⟨principal_support s d g,fun k => d ∈ F k,fun _ _ => principal_decodes hg⟩

theorem edge_prefix [Fintype K] {G : I → I → Prop} {side : I → Bool}
    (hs : ∀ i j, G i j → G j i) (ha : Across G side)
    (hd : ∀ i, (nb G i).card ≤ 100) (he : 0 < (arcs G).card) (e : Tag Y ↪ Bits R)
    (hb : editSlots (Fintype.card I) (Fintype.card Y) (height ((arcs G).card / 2)) ≤ b) :
    (∀ F : K → Finset (Bits Y), DirectedFormula (forbidden G) e b F) ↔
      Fintype.card K * ((arcs G).card / 2) < 2 ^ Fintype.card Y := by
  have hc := edge_card hs ha
  have hu : (arcs G).card / 2 = (basis (forbidden G)).card := by omega
  rw [hu] at hb ⊢
  exact directed_prefix (forbidden_proper G) (card_pos.mp (by omega))
    (fun i => (edge_rows hs ha i).trans (hd i)) e hb

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
