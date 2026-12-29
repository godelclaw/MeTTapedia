import Mettapedia.Combinatorics.WitnessRigidity.LabelAllocateNames

/-!
# Compact coverage at a local charge below six fifths
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {Ω P : Type*} [Fintype Ω] {g : Ω → Y → P}

omit [Fintype Ω] in
theorem Representatives.edit (hr : Representatives F U d R) (hl : U.card ≤ 65536)
    {w : Ω} {e : L ↪ P}
    (h : ∀ a, hits g (pool R) (e a) w ≤ 2 * U.card ∧
      ∀ j ∈ J \ U, ∃ y ∈ rest (F j) d R, g w y = e a)
    (hj : ∀ j, d ∈ F j → j ∈ J) :
    ∃ f : Y → Option L, Edited (g w) f ∧ Spans f F d := by
  let p (a : L) (y : Y) := y ∈ R a ∨ (g w y = e a ∧ y ∉ pool R)
  have hu : ∀ a b y, p a y → p b y → a = b := by
    rintro a b y (ha|ha) (hb|hb)
    · exact Classical.byContradiction fun hn => disjoint_left.mp (hr.separate hn) ha hb
    · exact (hb.2 (mem_pool ha)).elim
    · exact (ha.2 (mem_pool hb)).elim
    · exact e.injective (ha.1.symm.trans hb.1)
  obtain ⟨f,hf⟩ := partial_map hu
  refine ⟨f,⟨fun a => ⟨e a,R a,(pool R).filter (fun y => g w y = e a),
    (hr.size a).trans hl,?_,?_⟩⟩,?_⟩
  · rw [← tick_sum]
    exact (h a).1.trans (Nat.mul_le_mul_left 2 hl)
  · intro y
    rw [hf]
    by_cases hz : g w y = e a <;> simp [p,hz]
  · intro j hd a
    by_cases hi : j ∈ U
    · obtain ⟨y,hy,hb,hn⟩ := hr.meets j hi a
      exact ⟨y,hb,hn,(hf a y).mpr (Or.inl hy)⟩
    obtain ⟨y,hy,hb⟩ := (h a).2 j (mem_sdiff.mpr ⟨hj j hd,hi⟩)
    simp only [rest,mem_sdiff,mem_insert,not_or] at hy
    exact ⟨y,hy.1,hy.2.1,(hf a y).mpr (Or.inr ⟨hb,hy.2.2⟩)⟩

variable [Fintype K] [Nonempty L] [Fintype P]

theorem Affordable.edited [Nonempty Ω]
    (h : Affordable F (Fintype.card L) (incident F d))
    (hg : SmallTail g (Fintype.card L)) (hp : 2 * Fintype.card L ≤ Fintype.card P) :
    ∃ (w : Ω) (f : Y → Option L), Edited (g w) f ∧ Spans f F d := by
  obtain ⟨U,R,hr⟩ := h.allocate (d := d) Fintype.card_pos
  obtain ⟨w,e,he⟩ := hr.select h (fun _ hj => mem_incident.mp hj) hg hp
  exact ⟨w,hr.reps.edit hr.limit he (fun j hj => mem_incident.mpr hj)⟩

theorem Affordable.four_piece [Fintype Y] [AddCommGroup P] {F : K → Finset (Bits Y)}
    {d : Bits Y} (h : Affordable F (Fintype.card L) (incident F d))
    (hp : 2 * Fintype.card L ≤ Fintype.card P ∧ Fintype.card P ≤ 4 * Fintype.card L) :
    ∃ (w : FourSeed Y P) (f : Bits Y → Option L), Edited (four w) f ∧ Spans f F d :=
  h.edited (four_small Fintype.card_pos hp) hp.1

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
