import Mettapedia.Combinatorics.WitnessRigidity.LabelParts

/-!
# Sharp compact encodings for any point-separating list at equality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype K]

variable [Fintype L] [Nonempty L] {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
variable [Fintype P] {g : Ω → Y → P}
variable [Fintype Y]

theorem Quadratic.part_iff (hg : Quadratic g (2 * Fintype.card L))
    (hp : 2 * Fintype.card L ≤ Fintype.card P)
    (he : Fintype.card K * Fintype.card L ≤ Fintype.card Y) :
    (∃ (w : Ω) (d : Y) (f : Y → Option L), Edited (g w) f ∧ Spans f F d) ↔
      ¬ Parts F (Fintype.card L) := by
  constructor
  · rintro ⟨_,d,f,_,hf⟩ hh
    exact hh.obstruct _ d (hf.total (Classical.arbitrary _))
  intro hn
  obtain ⟨d,h⟩ := (tight_or_parts F he).resolve_right hn
  obtain ⟨w,f,hs⟩ := h.edited hg hp
  exact ⟨w,d,f,hs⟩

theorem equality [AddCommGroup P] {F : K → Finset (Bits Y)}
    (hp : 2 * Fintype.card L ≤ Fintype.card P ∧ Fintype.card P ≤ 4 * Fintype.card L)
    (he : Fintype.card K * Fintype.card L ≤ 2 ^ Fintype.card Y) :
    (∃ (w : FourSeed Y P) (d : Bits Y) (f : Bits Y → Option L),
      Edited (four w) f ∧ Spans f F d) ↔ ¬ Parts F (Fintype.card L) :=
  (four_tail hp).part_iff hp.1 (by simpa [Bits] using he)

theorem pair_separation [AddCommGroup P] {F : K → Finset (Bits Y)}
    (hp : 2 * Fintype.card L ≤ Fintype.card P ∧ Fintype.card P ≤ 4 * Fintype.card L)
    (he : Fintype.card K * Fintype.card L ≤ 2 ^ Fintype.card Y)
    (hl : 2 ≤ Fintype.card L) (hi : Function.Injective (incident F)) :
    ∃ (w : FourSeed Y P) (d : Bits Y) (f : Bits Y → Option L),
      Edited (four w) f ∧ Spans f F d :=
  (equality hp he).mpr (fun h => h.conflict hl hi)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
