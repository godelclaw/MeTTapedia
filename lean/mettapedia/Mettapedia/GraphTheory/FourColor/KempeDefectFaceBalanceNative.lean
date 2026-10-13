import Mettapedia.GraphTheory.FourColor.KempeDefectFaceBalance
import Mettapedia.GraphTheory.FourColor.KempeDefectObservationNative

/-! # Joint defect edge surplus in a literal six-port exterior

These ten pentagons, six hexagons and one outside face are the complete
facial incidence of the existing native exterior. Ordered stars identify
facial defects with the physical orientation observation for every proper
field. Each counted internal edge has two distinct incident faces.
No field enumeration, successful repair or general coverage is assumed.
-/

namespace Mettapedia.GraphTheory.FourColor.KempeDefectFaceBalanceNative

open KempeDefectFaceBalance KempeDefectCutLaw KempeDefectCutLawNative
open KempeDefectObservationNative
open scoped BigOperators

abbrev Face := Fin 17

def liftEdge (e : Internal) : Edge := ⟨e.val, by omega⟩

def pentagon : Fin 10 → Fin 5 → Internal :=
  ![![0, 4, 32, 33, 2], ![5, 8, 37, 38, 6], ![9, 12, 14, 16, 10], ![11, 39, 26, 13, 9], ![15, 21, 20, 17, 14], ![26, 40, 41, 28, 25], ![30, 38, 34, 32, 29], ![34, 37, 36, 35, 33], ![42, 48, 49, 43, 41], ![45, 50, 49, 47, 44]]

def hexagon : Fin 6 → Fin 6 → Internal :=
  ![![1, 21, 22, 23, 3, 0], ![2, 35, 19, 18, 20, 1], ![3, 24, 45, 31, 29, 4], ![6, 30, 31, 44, 46, 7], ![13, 25, 27, 22, 15, 12], ![23, 27, 28, 43, 50, 24]]

def outerEdges : Finset Internal := {5, 7, 8, 10, 11, 16, 17, 18, 19, 36, 39, 40, 42, 46, 47, 48}

def pentagonFace (f : Fin 10) : Face := ⟨f.val, by omega⟩
def hexagonFace (f : Fin 6) : Face := ⟨10 + f.val, by omega⟩

def faces (f : Face) : Finset Internal :=
  if hp : f.val < 10 then Finset.univ.image (pentagon ⟨f.val, hp⟩)
  else if hh : f.val < 16 then Finset.univ.image (hexagon ⟨f.val - 10, by omega⟩)
  else outerEdges

theorem pentagon_faces (f : Fin 10) :
    faces (pentagonFace f) = Finset.univ.image (pentagon f) := by
  simp [faces, pentagonFace]

theorem hexagon_faces (f : Fin 6) :
    faces (hexagonFace f) = Finset.univ.image (hexagon f) := by
  simp [faces, hexagonFace, show ¬10 + f.val < 10 by omega,
    show 10 + f.val < 16 by omega]

def FacialSlots (e previous next : Internal) : Prop :=
  ∃ i j : Fin 3,
    star (ends e).1 i = liftEdge e ∧ star (ends e).2 j = liftEdge e ∧
      ((star (ends e).1 (i - 1) = liftEdge previous ∧
        star (ends e).2 (j + 1) = liftEdge next) ∨
       (star (ends e).2 (j - 1) = liftEdge previous ∧
        star (ends e).1 (i + 1) = liftEdge next))

theorem pentagon_slots : ∀ f i,
    FacialSlots (pentagon f i) (pentagon f (i - 1)) (pentagon f (i + 1)) := by
  unfold FacialSlots
  decide +kernel

theorem hexagon_slots : ∀ f i,
    FacialSlots (hexagon f i) (hexagon f (i - 1)) (hexagon f (i + 1)) := by
  unfold FacialSlots
  decide +kernel

theorem pentagon_injective : ∀ f, Function.Injective (pentagon f) := by decide +kernel
theorem hexagon_injective : ∀ f, Function.Injective (hexagon f) := by decide +kernel

theorem edge_has_two_faces : ∀ e : Internal,
    (Finset.univ.filter fun f : Face => e ∈ faces f).card = 2 := by decide +kernel

def mask (C : Field) : Internal → Bool := nonsingular ends (orientation star C)

def word {n : ℕ} (C : Field) (cycle : Fin n → Internal) : Fin n → Fin 3 :=
  fun i => C (liftEdge (cycle i))

/-- This correspondence retains the source cyclic order, not only adjacency. -/
theorem cycle_geometry {n : ℕ} [NeZero n] (C : Field) (cycle : Fin n → Internal)
    (slots : ∀ i, FacialSlots (cycle i) (cycle (i - 1)) (cycle (i + 1))) :
    ProperCycle (word C cycle) ∧
      ∀ i, mask C (cycle i) = facialDefect (word C cycle) i := by
  have atStar (v : Vertex) := star_proper C v
  have nextNe (i : Fin n) : word C cycle i ≠ word C cycle (i + 1) := by
    obtain ⟨a, b, ea, eb, forward | backward⟩ := slots i
    · have h := (rotated_distinct (C ∘ star (ends (cycle i)).2)
        (atStar _) b).1
      simpa only [Function.comp_apply, eb, forward.2, word] using h
    · have h := (rotated_distinct (C ∘ star (ends (cycle i)).1)
        (atStar _) a).1
      simpa only [Function.comp_apply, ea, backward.2, word] using h
  refine ⟨nextNe, ?_⟩
  intro i
  obtain ⟨a, b, ea, eb, forward | backward⟩ := slots i
  · have h := shared_facial_defect (C ∘ star (ends (cycle i)).1)
      (C ∘ star (ends (cycle i)).2) (atStar _) (atStar _) a b
      (by simp only [Function.comp_apply, ea, eb])
    have hp := Bool.eq_iff_iff.mp h
    simp only [beq_iff_eq, decide_eq_true_eq] at hp
    apply Bool.eq_iff_iff.mpr
    dsimp only [mask, nonsingular, orientation, facialDefect]
    simp only [beq_iff_eq, decide_eq_true_eq]
    simpa only [Function.comp_apply, forward.1, forward.2, word] using hp
  · have h := shared_facial_defect (C ∘ star (ends (cycle i)).2)
      (C ∘ star (ends (cycle i)).1) (atStar _) (atStar _) b a
      (by simp only [Function.comp_apply, ea, eb])
    have hp := Bool.eq_iff_iff.mp h
    simp only [beq_iff_eq, decide_eq_true_eq] at hp
    apply Bool.eq_iff_iff.mpr
    dsimp only [mask, nonsingular, orientation, facialDefect]
    simp only [beq_iff_eq, decide_eq_true_eq]
    simpa only [Function.comp_apply, backward.1, backward.2, word, eq_comm] using hp

def degree (C : Field) : Face → ℕ := faceDegree faces (mask C)

def defectCount (C : Field) : ℕ := (Finset.univ.filter fun e => mask C e).card

theorem cycle_count (C : Field) {n : ℕ} [NeZero n] (cycle : Fin n → Internal)
    (injective : Function.Injective cycle)
    (slots : ∀ i, FacialSlots (cycle i) (cycle (i - 1)) (cycle (i + 1))) :
    cycleCount (word C cycle) = faceDegree (fun _ : Unit => Finset.univ.image cycle) (mask C) () := by
  obtain ⟨_, actual⟩ := cycle_geometry C cycle slots
  unfold cycleCount faceDegree
  have filtered : (Finset.univ.image cycle).filter (fun e => mask C e) =
      (Finset.univ.filter fun i => mask C (cycle i)).image cycle := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
  rw [filtered, Finset.card_image_of_injective _ injective]
  congr 1
  ext i
  simp only [Finset.mem_filter, actual i]

theorem pentagon_degree (C : Field) (f : Fin 10) : degree C (pentagonFace f) = 3 := by
  change faceDegree faces (mask C) (pentagonFace f) = 3
  rw [faceDegree, pentagon_faces]
  have count := cycle_count C (pentagon f) (pentagon_injective f) (pentagon_slots f)
  dsimp only [faceDegree] at count
  rw [← count]
  exact pentagon_count _ (cycle_geometry C (pentagon f) (pentagon_slots f)).1

theorem hexagon_degree (C : Field) (f : Fin 6) :
    degree C (hexagonFace f) = 0 ∨ degree C (hexagonFace f) = 2 ∨
      degree C (hexagonFace f) = 4 ∨ degree C (hexagonFace f) = 6 := by
  have count := cycle_count C (hexagon f) (hexagon_injective f) (hexagon_slots f)
  have actual : degree C (hexagonFace f) = cycleCount (word C (hexagon f)) := by
    unfold degree faceDegree
    rw [hexagon_faces]
    exact count.symm
  rw [actual]
  exact hexagon_count _ (cycle_geometry C (hexagon f) (hexagon_slots f)).1

theorem degree_sum (C : Field) : (∑ f, degree C f) = 2 * defectCount C :=
  sum_face_degrees faces (mask C) edge_has_two_faces

def bounded : Finset Face := Finset.univ.erase 16
def pentagons : Finset Face := Finset.univ.filter fun f => f.val < 10
def activeFaces (C : Field) : Finset Face := Finset.univ.filter fun f => degree C f ≠ 0
def activeBounded (C : Field) : Finset Face := bounded.filter fun f => degree C f ≠ 0

theorem bounded_lower (C : Field) : ∀ f ∈ bounded,
    2 * (if degree C f = 0 then 0 else 1) +
      (if f ∈ pentagons then 1 else 0) ≤ degree C f := by
  intro f hf
  have fb : f.val < 16 := by
    have different : f ≠ 16 := (Finset.mem_erase.mp hf).1
    have := f.isLt
    by_contra h
    exact different (Fin.ext (by omega))
  by_cases fp : f.val < 10
  · let p : Fin 10 := ⟨f.val, fp⟩
    have same : pentagonFace p = f := rfl
    have count : degree C f = 3 := same ▸ pentagon_degree C p
    simp [count, pentagons, fp]
  · let h : Fin 6 := ⟨f.val - 10, by omega⟩
    have same : hexagonFace h = f := Fin.ext (by dsimp [hexagonFace, h]; omega)
    have count := same ▸ hexagon_degree C h
    have notPent : f ∉ pentagons := by simp [pentagons, fp]
    simp only [notPent, ↓reduceIte, add_zero]
    split_ifs <;> omega

/-- Ten actual pentagons force five extra defect edges beyond the active
bounded face count, for every proper colouring of the complete exterior. -/
theorem bounded_edge_surplus (C : Field) :
    (activeBounded C).card + 5 ≤ defectCount C := by
  have subset : pentagons ⊆ bounded := by decide +kernel
  have cardinal : pentagons.card = 10 := by decide +kernel
  have total : (∑ f ∈ bounded, degree C f) ≤ 2 * defectCount C := by
    rw [← degree_sum C]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have lower := bounded_face_surplus bounded pentagons (degree C)
    (defectCount C) subset (bounded_lower C) total
  rw [cardinal] at lower
  change 2 * (activeBounded C).card + 10 ≤ 2 * defectCount C at lower
  omega

/-- Adding the outside face can account for at most one further active
dual vertex; the joint defect edges still exceed the active faces by four. -/
theorem joint_edge_surplus (C : Field) :
    (activeFaces C).card + 4 ≤ defectCount C := by
  have subset : activeFaces C ⊆ insert 16 (activeBounded C) := by
    intro f hf
    by_cases outer : f = 16
    · exact Finset.mem_insert.mpr (Or.inl outer)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨outer, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp hf).2⟩))
  have bound := (Finset.card_mono subset).trans (Finset.card_insert_le 16 (activeBounded C))
  have := bounded_edge_surplus C
  omega

/-- In particular the actual edge and face counts cannot satisfy the edge
budget of any nonempty forest retaining this complete joint incidence. -/
theorem no_forest_edge_budget (C : Field) :
    ¬ defectCount C + 1 ≤ (activeFaces C).card := by
  have := joint_edge_surplus C
  omega

end Mettapedia.GraphTheory.FourColor.KempeDefectFaceBalanceNative
