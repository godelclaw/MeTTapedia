import Mettapedia.Combinatorics.WitnessRigidity.LabelPalette

/-!
# Changing a bounded list of points in each selected fiber
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

variable {Ω P : Type*} [Fintype Ω] {g : Ω → Y → P}

/-- The extra palette entries can stay unnamed. -/
structure Edited (f : Y → P) (h : Y → Option L) : Prop where
  test : ∀ a, ∃ (b : P) (adds drops : Finset Y),
    adds.card ≤ 65536 ∧ drops.card ≤ 131072 ∧
    ∀ y, h y = some a ↔ y ∈ adds ∨ (f y = b ∧ y ∉ drops)

def Spans (h : Y → Option L) (F : K → Finset Y) (d : Y) :=
  ∀ j, d ∈ F j → ∀ a, ∃ y ∈ F j, y ≠ d ∧ h y = some a

omit [Fintype L] [Fintype Ω] in
theorem Spans.total {h : Y → Option L} (hs : Spans h F d) (a : L) :
    Complete (fun y => (h y).getD a) F d := by
  intro j hj b
  obtain ⟨y,hy,hne,he⟩ := hs j hj b
  exact ⟨y,hy,hne,by simp [he]⟩

omit [Fintype L] [Fintype Ω] in
theorem partial_map {p : L → Y → Prop}
    (hu : ∀ a b y, p a y → p b y → a = b) :
    ∃ h : Y → Option L, ∀ a y, h y = some a ↔ p a y := by
  let h (y : Y) := if hy : ∃ a, p a y then some hy.choose else none
  refine ⟨h,fun a y => ?_⟩
  by_cases hy : ∃ a, p a y
  · rw [show h y = some hy.choose from dite_eq_left hy,Option.some.injEq]
    exact ⟨fun he => he ▸ hy.choose_spec,hu _ _ _ hy.choose_spec⟩
  rw [show h y = none from dite_eq_right hy]
  exact iff_of_false (by simp) fun ha => hy ⟨a,ha⟩

omit [Fintype Ω] in
theorem Reduction.edit (hr : Reduction F J U d R) {w : Ω} {e : L ↪ P}
    (h : ∀ a, hits g (pool R) (e a) w ≤ 2 * U.card ∧
      ∀ j ∈ J \ U, ∃ y ∈ rest (F j) d R, g w y = e a)
    (hj : ∀ j, d ∈ F j → j ∈ J) :
    ∃ f : Y → Option L, Edited (g w) f ∧ Spans f F d := by
  let p (a : L) (y : Y) := y ∈ R a ∨ (g w y = e a ∧ y ∉ pool R)
  have he (a : L) (y : Y) (hy : y ∈ R a) : y ∈ pool R :=
    mem_biUnion.mpr ⟨a,mem_univ _,hy⟩
  have hu : ∀ a b y, p a y → p b y → a = b := by
    rintro a b y (ha|ha) (hb|hb)
    · exact Classical.byContradiction fun hn => disjoint_left.mp (hr.reps.separate hn) ha hb
    · exact (hb.2 (he _ _ ha)).elim
    · exact (ha.2 (he _ _ hb)).elim
    · exact e.injective (ha.1.symm.trans hb.1)
  obtain ⟨f,hf⟩ := partial_map hu
  refine ⟨f,⟨fun a => ⟨e a,R a,(pool R).filter (fun y => g w y = e a),
    (hr.reps.size a).trans hr.limit,?_,?_⟩⟩,?_⟩
  · rw [← tick_sum]
    exact (h a).1.trans (Nat.mul_le_mul_left 2 hr.limit)
  · intro y
    rw [hf]
    by_cases hz : g w y = e a <;> simp [p,hz]
  · intro j hd a
    by_cases hi : j ∈ U
    · obtain ⟨y,hy,hb,hn⟩ := hr.reps.meets j hi a
      exact ⟨y,hb,hn,(hf a y).mpr (Or.inl hy)⟩
    obtain ⟨y,hy,hb⟩ := (h a).2 j (mem_sdiff.mpr ⟨hj j hd,hi⟩)
    simp only [rest,mem_sdiff,mem_insert,not_or] at hy
    exact ⟨y,hy.1,hy.2.1,(hf a y).mpr (Or.inr ⟨hb,hy.2.2⟩)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
