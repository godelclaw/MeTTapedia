import Mettapedia.Combinatorics.WitnessRigidity.LabelEdit

/-!
# Exact post-choice threshold with four affine pieces and bounded edits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {Ω P : Type*} [Fintype Ω] {g : Ω → Y → P}

variable [Fintype K] [Fintype P] [Nonempty L]

theorem Quadratic.post [Fintype Y] [Nonempty Ω]
    (hg : Quadratic g (2 * Fintype.card L)) (hp : 2 * Fintype.card L ≤ Fintype.card P)
    (F : K → Finset Y) (hu : Fintype.card K * Fintype.card L < Fintype.card Y) :
    ∃ (w : Ω) (d : Y) (h : Y → Option L), Edited (g w) h ∧ Spans h F d := by
  obtain ⟨d,h⟩ := low_point F univ (q := Fintype.card L) (by rwa [card_univ])
  have hd : ∀ j ∈ univ.filter (fun j => d ∈ F j), d ∈ F j :=
    fun _ hj => (mem_filter.mp hj).2
  obtain ⟨U,R,hr⟩ := h.reduce hd Fintype.card_pos
  obtain ⟨w,e,he⟩ := hr.select h hd hg hp
  exact ⟨w,d,hr.edit he (fun j hj => mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

abbrev FourSeed (Y P : Type*) :=
  (Seed Y (Fin 2) × Seed Y (Fin 2)) × ((Fin 2 × Fin 2) → Seed Y P)

variable [Fintype Y] [AddCommGroup P]

def four (w : FourSeed Y P) (y : Bits Y) := splitLabel (cross label) label w y

omit [Fintype K] in
theorem four_tail (hp : 2 * Fintype.card L ≤ Fintype.card P ∧ Fintype.card P ≤ 4 * Fintype.card L) :
    Quadratic (four (Y := Y) (P := P)) (2 * Fintype.card L) := by
  have he := (regular (I := Y) (L := Fin 2)).collisions (by simp)
  have hh : 0 < Fintype.card L := Fintype.card_pos
  exact two_split he regular (by omega) (by omega)

theorem succinct_iff (hp : 2 * Fintype.card L ≤ Fintype.card P ∧ Fintype.card P ≤ 4 * Fintype.card L) :
    (∀ F : K → Finset (Bits Y), ∃ (w : FourSeed Y P) (d : Bits Y) (h : Bits Y → Option L),
      Edited (four w) h ∧ Spans h F d) ↔
      Fintype.card K * Fintype.card L < 2 ^ Fintype.card Y := by
  have he : Fintype.card (Bits Y) = 2^Fintype.card Y := by simp [Bits]
  constructor
  · intro hn
    rw [← he,← post_iff]
    intro F
    obtain ⟨_,d,h,_,hs⟩ := hn F
    exact ⟨_,d,hs.total (Classical.arbitrary L)⟩
  intro hu F
  exact (four_tail hp).post hp.1 F (by rwa [he])

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
