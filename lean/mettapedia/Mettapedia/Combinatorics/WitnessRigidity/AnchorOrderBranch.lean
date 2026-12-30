import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTight

/-!
# Two different departure sites allow a cycle that misses a private edge on each side
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Dual

variable {X I : Type*} {R T : X → X → Prop} {c p : X → X → ℝ} {a b n m : ℕ}

variable {C D E : Cycle R} {x y : X}

def branches (C D : Cycle R) :=
  (C.nodes ∩ D.nodes) \ ((support C ∩ support D).image Prod.fst)

theorem private_edge (h : x ∈ branches C D) {e : X × X}
    (he : e ∈ support C) (hx : e.1 = x) : e ∉ support D :=
  fun hd => (mem_sdiff.mp h).2 (mem_image.mpr ⟨e,mem_inter.mpr ⟨he,hd⟩,hx⟩)

theorem private_miss (h : x ∈ branches C D)
    (hs : support E ⊆ support C ∪ support D)
    (ht : ∀ e ∈ support E, e.1 = x → e ∈ support D) :
    support D ∪ support E ⊂ support C ∪ support D := by
  let i : ↥C.nodes := ⟨x,(mem_inter.mp (mem_sdiff.mp h).1).1⟩
  have hn := private_edge h (supported C i) rfl
  refine ⟨union_subset subset_union_right hs,?_⟩
  intro hi
  have he := (mem_union.mp (hi (mem_union_left _ (supported C i)))).resolve_left hn
  exact hn (ht _ he rfl)

theorem policy (hx : x ∈ branches C D) (hy : y ∈ branches C D) (hne : x ≠ y) :
    ∃ E : Cycle R, support E ⊆ support C ∪ support D ∧
      support C ∪ support E ⊂ support C ∪ support D ∧
      support E ∪ support D ⊂ support C ∪ support D := by
  let S := C.nodes ∪ D.nodes
  have ht (z) (hz : z ∈ S) : ∃ w, w ∈ S ∧ (z,w) ∈ support C ∪ support D ∧
      (z = x → (z,w) ∈ support D) ∧ (z = y → (z,w) ∈ support C) := by
    by_cases h : z ∈ C.nodes ∧ z ≠ x
    · let i : ↥C.nodes := ⟨z,h.1⟩
      exact ⟨_,mem_union_left _ (C.step i).property,mem_union_left _ (supported C i),
        fun e => (h.2 e).elim,fun _ => supported C i⟩
    have hu : z ∈ D.nodes := by
      by_cases he : z = x
      · exact he ▸ (mem_inter.mp (mem_sdiff.mp hx).1).2
      exact (mem_union.mp hz).resolve_left (fun hn => h ⟨hn,he⟩)
    have hv : z ≠ y := by
      rintro rfl
      exact h ⟨(mem_inter.mp (mem_sdiff.mp hy).1).1,hne.symm⟩
    let j : ↥D.nodes := ⟨z,hu⟩
    exact ⟨_,mem_union_right _ (D.step j).property,mem_union_right _ (supported D j),
      fun _ => supported D j,fun e => (hv e).elim⟩
  let g (z) := if h : z ∈ S then (ht z h).choose else z
  have hg (z) (hz : z ∈ S) : g z ∈ S ∧ (z,g z) ∈ support C ∪ support D ∧
      (z = x → (z,g z) ∈ support D) ∧ (z = y → (z,g z) ∈ support C) := by
    simpa only [g,dite_eq_left hz] using (ht z hz).choose_spec
  have hf (z) (hz : z ∈ S) : R z (g z) ∧ z ≠ g z := by
    rcases mem_union.mp (hg z hz).2.1 with h|h
    · exact allowed h
    exact allowed h
  obtain ⟨E,he,eq⟩ := choose_cycle (C.alive.mono (show C.nodes ⊆ S from subset_union_left)) g
    (fun z hz => (hg z hz).1) (fun z hz => (hf z hz).2.symm) (fun z hz => (hf z hz).1)
  have pick (e : X × X) (h : e ∈ support E) :
      e ∈ support C ∪ support D ∧ (e.1 = x → e ∈ support D) ∧ (e.1 = y → e ∈ support C) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    unfold arc
    rw [eq]
    exact (hg _ (he i.property)).2
  have hs : support E ⊆ support C ∪ support D := fun _ h => (pick _ h).1
  refine ⟨E,hs,?_,?_⟩
  · have hy' : y ∈ branches D C := by simpa only [branches,inter_comm] using hy
    rw [union_comm (support C) (support D)]
    exact private_miss hy' (by rwa [union_comm]) (fun e h => (pick e h).2.2)
  rw [union_comm (support E)]
  exact private_miss hx hs (fun e h => (pick e h).2.1)

end Dual
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
