import Mettapedia.Combinatorics.WitnessRigidity.LabelTightReserve

/-!
# All incident columns with total charge at most one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {K Y L : Type*} {F : K → Finset Y} {d : Y}
variable {J U : Finset K} {q n : ℕ}

variable [Fintype L] {R : L → Finset Y}

theorem Reduction.residual (hr : Reduction F J U d R) :
    Reduction F (J \ U) U d R := by
  refine ⟨hr.reps,hr.limit,?_,?_⟩
  · exact fun _ hj => hr.large _ (mem_sdiff.mp hj).1
  · exact fun _ hj => hr.half _ (mem_sdiff.mp hj).1

def incident [Fintype K] (F : K → Finset Y) (d : Y) := univ.filter (fun j => d ∈ F j)

variable [Fintype K] [Nonempty L] {Ω P : Type*} [Fintype Ω] [Nonempty Ω]
variable [Fintype P] {g : Ω → Y → P}

theorem mem_incident {j : K} : j ∈ incident F d ↔ d ∈ F j := by simp [incident]

theorem Tight.edited (h : Tight F (Fintype.card L) (incident F d))
    (hg : Quadratic g (2 * Fintype.card L))
    (hp : 2 * Fintype.card L ≤ Fintype.card P) :
    ∃ (w : Ω) (f : Y → Option L), Edited (g w) f ∧ Spans f F d := by
  have hd : ∀ j ∈ incident F d, d ∈ F j := fun _ hj => mem_incident.mp hj
  obtain ⟨U,R,hr,hl⟩ := h.reduce hd Fintype.card_pos
  obtain ⟨w,e,he⟩ := hr.residual.select hl (fun j hj => hd j (mem_sdiff.mp hj).1) hg hp
  refine ⟨w,hr.edit (w := w) (e := e) (fun a => ⟨(he a).1,?_⟩)
    (fun _ hj => mem_incident.mpr hj)⟩
  exact fun _ hj => (he a).2 _ (mem_sdiff.mpr ⟨hj,(mem_sdiff.mp hj).2⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
