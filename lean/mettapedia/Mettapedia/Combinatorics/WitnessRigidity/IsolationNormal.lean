import Mettapedia.Combinatorics.WitnessRigidity.IsolationBlank

/-!
# Exact capacity for one shared incidence table and succinct label tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {I L Y K : Type*} {s : Finset (Bits I)} {T : I → Finset L}

def canonical (s : Finset (Bits I)) (d : Y) (g : Y → Option ↥(basis s)) :=
  fun x => extend d g (Enabled (blanks (rows s)) x)

theorem canonical_eq (hp : Proper s) (d : Y) (g : Y → Option ↥(basis s)) :
    canonical s d g = principal s d g := funext (table_principal hp d g)

theorem normal_iff (hp : Proper s) (F : K → Finset Y) (d : Y) :
    (∃ R : Bits I → Y → Prop, Supported s R d ∧ Determines s R F) ↔
      ∃ g : Y → Option ↥(basis s), Determines s (canonical s d g) F := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (directed_iff ⟨_,hp⟩).mp h
    refine ⟨g,?_⟩
    rw [canonical_eq hp]
    exact ⟨fun k => d ∈ F k,fun _ _ => principal_decodes hg⟩
  rintro ⟨g,hg⟩
  exact ⟨_,incidence_support (rows_represent hp).blanks d g,hg⟩

variable [Fintype K] [Fintype Y]

theorem normal_capacity {P : Type*} [Fintype P] [AddCommGroup P] (hp : Proper s)
    (hs : (basis s).Nonempty)
    (hb : 2 * (basis s).card ≤ Fintype.card P ∧ Fintype.card P ≤ 4 * (basis s).card) :
    (∀ F : K → Finset (Bits Y),
      ∃ (w : FourSeed Y P) (d : Bits Y) (g : Bits Y → Option ↥(basis s)),
        Edited (four w) g ∧ Determines s (canonical s d g) F) ↔
    Fintype.card K * (basis s).card < 2 ^ Fintype.card Y := by
  constructor
  · intro h
    rw [← show Fintype.card (Bits Y) = 2 ^ Fintype.card Y by simp [Bits]]
    apply (directed_capacity ⟨_,hp⟩ hs).mp
    intro F
    obtain ⟨_,d,g,_,hg⟩ := h F
    exact ⟨d,(normal_iff hp F d).mpr ⟨g,hg⟩⟩
  intro h F
  have : Nonempty ↥(basis s) := nonempty_coe_sort.mpr hs
  rw [← Fintype.card_coe] at hb h
  obtain ⟨w,d,g,he,hg⟩ := (succinct_iff hb).mpr h F
  exact ⟨w,d,g,he,fun k => d ∈ F k,fun _ _ => blanks_decode (rows_represent hp) hg⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
