import Mettapedia.GraphTheory.FourColor.PentagonalCollarNoncollision

/-!
# Complete boundaries of pentagonal collars, retaining chords

The fresh vertex quotient may have additional edges between hexagonal
output candidates. Those edges remain internal. Original facial closure
derives the complete incoming interface and all cycle incidences; the
enlarged shore's boundary consists exactly of the unpaired output candidates.
No chordlessness premise or favourable colouring is used.
-/

namespace Mettapedia.GraphTheory.FourColor.TubeSlab.ZigzagSlab

open ZigzagRing PhysicalForkCodeFaces GoertzelV24HexFaceRungType
open GoertzelV24RotationCutDartDecomposition

noncomputable section
attribute [local instance] Classical.propDecidable
universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : ℕ} [NeZero k]
  {inner : V → Prop} (S : ZigzagSlab RS k inner)

/-- The actual ambient vertices of the condensed collar. -/
def collarRegion (v : V) : Prop := ∃ w : Vtx k, v = S.collarVertex w

/-- Candidate outputs occur only at the hexagonal positions of the old seam. -/
def HexPort := {i : Fin k // (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 6}

def collarOutput (i : S.HexPort) : RS.D :=
  RS.rho (RS.rho (S.collarMiddle i.1))

def collarUnion (v : V) : Prop := S.inner' v ∨ S.collarRegion v

theorem collarInput_region (i : Fin k) : S.collarRegion (RS.vertOf (S.collarInput i)) :=
  ⟨.inl i, rfl⟩

theorem collarMiddle_region (i : Fin k) : S.collarRegion (RS.vertOf (S.collarMiddle i)) :=
  ⟨.inr i, rfl⟩

theorem collarOutput_vertex (i : S.HexPort) :
    RS.vertOf (S.collarOutput i) = RS.vertOf (S.collarMiddle i.1) := by
  simp only [collarOutput, RS.vert_rho]

theorem collarOutput_region (i : S.HexPort) : S.collarRegion (RS.vertOf (S.collarOutput i)) := by
  rw [S.collarOutput_vertex]
  exact S.collarMiddle_region _

theorem collarInput_mate_old (i : Fin k) :
    S.inner' (RS.vertOf (RS.alpha (S.collarInput i))) := by
  simpa only [collarInput, RS.alpha_involutive] using S.slab_inner' (.inr (.inr i))

variable (hC : Cubic3 RS) (hS : S.RotationCompatible)
  (short : ∀ i : Fin k, (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5 ∨
    (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 6)
include hC hS short

theorem collarRegion_fresh {v : V} (hv : S.collarRegion v) : ¬ S.inner' v := by
  obtain ⟨w, rfl⟩ := hv
  exact S.short_collarVertex_outside hC hS short w

omit hC in
/-- The joined pentagonal names are replaced by their incoming representative. -/
theorem collarRegion_canonical (v : V) : S.collarRegion v ↔
    (∃ i : Fin k, v = RS.vertOf (S.collarInput i)) ∨
      ∃ j : S.HexPort, v = RS.vertOf (S.collarMiddle j.1) := by
  constructor
  · rintro ⟨w, hv⟩
    cases w with
    | inl i => exact Or.inl ⟨i, hv⟩
    | inr j =>
      rcases short j with hp | hh
      · exact Or.inl ⟨j + 1, hv.trans (S.pentagonal_collar_vertex_join hS j hp)⟩
      · exact Or.inr ⟨⟨j, hh⟩, hv⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact S.collarInput_region i
    · exact S.collarMiddle_region j.1

/-- The preceding original cycle edge is read without assuming a hexagonal seam. -/
theorem collar_previous_edge (i : Fin k) :
    RS.alpha (RS.rho (RS.rho (S.collarInput i))) = RS.rho (S.collarMiddle (i - 1)) ∨
      RS.alpha (RS.rho (RS.rho (S.collarInput i))) = RS.rho (S.collarInput (i - 1)) := by
  rcases short (i - 1) with hp | hh
  · have join := S.pentagonal_collar_join hS (i - 1) hp
    simp only [sub_add_cancel] at join
    have back : RS.rho (RS.rho (S.collarInput i)) = S.collarMiddle (i - 1) := by
      simpa only [hC.cube] using (congrArg (fun d => RS.rho (RS.rho d)) join).symm
    right
    rw [back]
    simp only [collarMiddle, RS.alpha_involutive]
  · have back := congrArg RS.alpha (S.six_second_edge hC hS (i - 1) hh)
    simp only [RS.alpha_involutive, sub_add_cancel] at back
    exact Or.inl back.symm

private theorem input_cycle_mate_region (i : Fin k) :
    S.collarRegion (RS.vertOf (RS.alpha (RS.rho (S.collarInput i)))) ∧
      S.collarRegion (RS.vertOf (RS.alpha (RS.rho (RS.rho (S.collarInput i))))) := by
  constructor
  · exact S.collarMiddle_region i
  · rcases S.collar_previous_edge hC hS short i with he | he
    · rw [he, RS.vert_rho]; exact S.collarMiddle_region _
    · rw [he, RS.vert_rho]; exact S.collarInput_region _

private theorem output_ne_input_star (i : S.HexPort) (j : Fin k) (n : ℕ) :
    S.collarOutput i ≠ (RS.rho ^ n) (S.collarInput j) := by
  intro hd
  have hv : RS.vertOf (S.collarMiddle i.1) = RS.vertOf (S.collarInput j) := by
    simpa only [S.collarOutput_vertex, vertOf_rho_pow] using congrArg RS.vertOf hd
  have hp := ((S.short_collar_mixed_iff hC hS short j i.1).mp hv).2
  have hh := i.2
  omega

private theorem output_ne_middle (i : S.HexPort) (j : Fin k) :
    S.collarOutput i ≠ S.collarMiddle j := by
  intro hd
  have hv : RS.vertOf (S.collarMiddle i.1) = RS.vertOf (S.collarMiddle j) := by
    simpa only [S.collarOutput_vertex] using congrArg RS.vertOf hd
  have hij := S.short_collarMiddle_vertex_injective hC hS short hv
  subst j
  have hr := congrArg RS.rho hd
  change RS.rho (RS.rho (RS.rho (S.collarMiddle i.1))) = RS.rho (S.collarMiddle i.1) at hr
  rw [hC.cube] at hr
  exact hC.moves _ hr.symm

private theorem output_ne_rotated_middle (i : S.HexPort) (j : Fin k) :
    S.collarOutput i ≠ RS.rho (S.collarMiddle j) := by
  intro hd
  have hv : RS.vertOf (S.collarMiddle i.1) = RS.vertOf (S.collarMiddle j) := by
    simpa only [S.collarOutput_vertex, RS.vert_rho] using congrArg RS.vertOf hd
  have hij := S.short_collarMiddle_vertex_injective hC hS short hv
  subst j
  exact hC.moves _ (RS.rho.injective hd)

private theorem output_ne_old_output (i : S.HexPort) (j : Fin k) :
    S.collarOutput i ≠ S.ι (.inr (.inr j)) := by
  intro hd
  apply S.collarRegion_fresh hC hS short (S.collarOutput_region i)
  rw [hd]
  exact S.slab_inner' _

theorem collarOutput_injective : Function.Injective S.collarOutput := by
  intro i j hd
  apply Subtype.ext
  apply S.short_collarMiddle_vertex_injective hC hS short
  simpa only [S.collarOutput_vertex] using congrArg RS.vertOf hd

/-- An output cannot return to any part of the original retained shore. -/
theorem collarOutput_mate_not_old (i : S.HexPort) :
    ¬ S.inner' (RS.vertOf (RS.alpha (S.collarOutput i))) := by
  intro hi
  let b : BoundaryDart RS S.inner' := ⟨⟨RS.alpha (S.collarOutput i), hi⟩, by
    rw [RS.alpha_involutive]
    exact S.collarRegion_fresh hC hS short (S.collarOutput_region i)⟩
  obtain ⟨j, hj⟩ := S.outPort_surjective b
  have he := congrArg RS.alpha (congrArg (fun b : BoundaryDart RS S.inner' => b.1.1) hj)
  change S.collarInput j = RS.alpha (RS.alpha (S.collarOutput i)) at he
  rw [RS.alpha_involutive] at he
  exact S.output_ne_input_star hC hS short i j 0 (by simpa only [pow_zero, Equiv.Perm.one_apply] using he.symm)

/-- Every extra edge is a pairing of original hexagonal output candidates. -/
theorem collarOutput_mate_region_iff (i : S.HexPort) :
    S.collarRegion (RS.vertOf (RS.alpha (S.collarOutput i))) ↔
      ∃ j : S.HexPort, RS.alpha (S.collarOutput i) = S.collarOutput j := by
  constructor
  · intro hv
    rcases (S.collarRegion_canonical hS short _).mp hv with ⟨j, hj⟩ | ⟨j, hj⟩
    · rcases hC.fiber (S.collarInput j) (RS.alpha (S.collarOutput i)) hj with hd | hd | hd
      · have he := congrArg RS.alpha hd
        rw [RS.alpha_involutive] at he
        exact (S.output_ne_old_output hC hS short i j (by simpa only [collarInput, RS.alpha_involutive] using he)).elim
      · have he := congrArg RS.alpha hd
        rw [RS.alpha_involutive] at he
        exact (S.output_ne_middle hC hS short i j he).elim
      · have he := congrArg RS.alpha hd
        rw [RS.alpha_involutive] at he
        rcases S.collar_previous_edge hC hS short j with back | back
        · exact (S.output_ne_rotated_middle hC hS short i (j - 1) (he.trans back)).elim
        · exact (S.output_ne_input_star hC hS short i (j - 1) 1
            (by simpa only [pow_one] using he.trans back)).elim
    · rcases hC.fiber (S.collarMiddle j.1) (RS.alpha (S.collarOutput i)) hj with hd | hd | hd
      · have he := congrArg RS.alpha hd
        rw [RS.alpha_involutive] at he
        exact (S.output_ne_input_star hC hS short i j.1 1
          (by simpa only [collarMiddle, RS.alpha_involutive, pow_one] using he)).elim
      · have he := congrArg RS.alpha hd
        rw [RS.alpha_involutive] at he
        exact (S.output_ne_input_star hC hS short i (j.1 + 1) 2
          (by simpa only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
            using he.trans (S.six_second_edge hC hS j.1 j.2))).elim
      · exact ⟨j, hd⟩
  · rintro ⟨j, he⟩
    rw [he]
    exact S.collarOutput_region j

/-- The incoming half-edges are exactly the original ordered cut mates. -/
theorem collar_input_complete (d : RS.D) :
    S.collarRegion (RS.vertOf d) ∧ S.inner' (RS.vertOf (RS.alpha d)) ↔
      ∃ i : Fin k, d = S.collarInput i := by
  constructor
  · rintro ⟨hv, old⟩
    rcases (S.collarRegion_canonical hS short _).mp hv with ⟨i, hi⟩ | ⟨i, hi⟩
    · rcases hC.fiber (S.collarInput i) d hi with hd | hd | hd
      · exact ⟨i, hd⟩
      · rw [hd] at old
        exact (S.collarRegion_fresh hC hS short (S.input_cycle_mate_region hC hS short i).1 old).elim
      · rw [hd] at old
        exact (S.collarRegion_fresh hC hS short (S.input_cycle_mate_region hC hS short i).2 old).elim
    · rcases hC.fiber (S.collarMiddle i.1) d hi with hd | hd | hd
      · rw [hd, collarMiddle, RS.alpha_involutive, RS.vert_rho] at old
        exact (S.collarRegion_fresh hC hS short (S.collarInput_region i.1) old).elim
      · rw [hd, S.six_second_edge hC hS i.1 i.2, RS.vert_rho, RS.vert_rho] at old
        exact (S.collarRegion_fresh hC hS short (S.collarInput_region (i.1 + 1)) old).elim
      · rw [hd] at old
        exact (S.collarOutput_mate_not_old hC hS short i old).elim
  · rintro ⟨i, rfl⟩
    exact ⟨S.collarInput_region i, S.collarInput_mate_old i⟩

/-- The enlarged shore's complete boundary excludes precisely the paired outputs. -/
theorem collar_boundary_complete (d : RS.D) :
    S.collarUnion (RS.vertOf d) ∧ ¬ S.collarUnion (RS.vertOf (RS.alpha d)) ↔
      ∃ i : S.HexPort, d = S.collarOutput i ∧
        ¬ ∃ j : S.HexPort, RS.alpha (S.collarOutput i) = S.collarOutput j := by
  constructor
  · rintro ⟨old | region, outside⟩
    · let b : BoundaryDart RS S.inner' := ⟨⟨d, old⟩, fun h => outside (Or.inl h)⟩
      obtain ⟨i, hi⟩ := S.outPort_surjective b
      have hd := congrArg (fun b : BoundaryDart RS S.inner' => b.1.1) hi
      change S.ι (.inr (.inr i)) = d at hd
      apply (outside ?_).elim
      rw [← hd]
      exact Or.inr (S.collarInput_region i)
    · rcases (S.collarRegion_canonical hS short _).mp region with ⟨i, hi⟩ | ⟨i, hi⟩
      · rcases hC.fiber (S.collarInput i) d hi with hd | hd | hd
        · exact (outside (Or.inl (hd ▸ S.collarInput_mate_old i))).elim
        · exact (outside (Or.inr (hd ▸ (S.input_cycle_mate_region hC hS short i).1))).elim
        · exact (outside (Or.inr (hd ▸ (S.input_cycle_mate_region hC hS short i).2))).elim
      · rcases hC.fiber (S.collarMiddle i.1) d hi with hd | hd | hd
        · apply (outside (Or.inr ?_)).elim
          rw [hd, collarMiddle, RS.alpha_involutive, RS.vert_rho]
          exact S.collarInput_region i.1
        · apply (outside (Or.inr ?_)).elim
          rw [hd, S.six_second_edge hC hS i.1 i.2, RS.vert_rho, RS.vert_rho]
          exact S.collarInput_region (i.1 + 1)
        · refine ⟨i, hd, ?_⟩
          intro chord
          apply outside
          exact Or.inr (hd ▸ (S.collarOutput_mate_region_iff hC hS short i).mpr chord)
  · rintro ⟨i, rfl, unpaired⟩
    refine ⟨Or.inr (S.collarOutput_region i), ?_⟩
    rintro (old | region)
    · exact S.collarOutput_mate_not_old hC hS short i old
    · exact unpaired ((S.collarOutput_mate_region_iff hC hS short i).mp region)

/-- Original incoming positions index the complete incoming interface. -/
def CollarIncoming := {d : RS.D //
  S.collarRegion (RS.vertOf d) ∧ S.inner' (RS.vertOf (RS.alpha d))}

def collarInPort (i : Fin k) : S.CollarIncoming :=
  ⟨S.collarInput i, S.collarInput_region i, S.collarInput_mate_old i⟩

def collarInEquiv : Fin k ≃ S.CollarIncoming :=
  Equiv.ofBijective S.collarInPort ⟨by
    intro i j he
    exact S.collarInput_injective (congrArg Subtype.val he), by
    rintro ⟨d, hd⟩
    obtain ⟨i, hi⟩ := (S.collar_input_complete hC hS short d).mp hd
    exact ⟨i, Subtype.ext hi.symm⟩⟩

/-- Outgoing positions keep their original indices and omit chord pairs. -/
def FreeHexPort := {i : S.HexPort //
  ¬ ∃ j : S.HexPort, RS.alpha (S.collarOutput i) = S.collarOutput j}

def collarOutPort (i : S.FreeHexPort) : BoundaryDart RS S.collarUnion := by
  have h := (S.collar_boundary_complete hC hS short (S.collarOutput i.1)).mpr
    ⟨i.1, rfl, i.2⟩
  exact ⟨⟨S.collarOutput i.1, h.1⟩, h.2⟩

def collarOutEquiv : S.FreeHexPort ≃ BoundaryDart RS S.collarUnion :=
  Equiv.ofBijective (S.collarOutPort hC hS short) ⟨by
    intro i j he
    apply Subtype.ext
    apply S.collarOutput_injective hC hS short
    exact congrArg (fun b : BoundaryDart RS S.collarUnion => b.1.1) he, by
    rintro ⟨⟨d, within⟩, outside⟩
    obtain ⟨i, hi, unpaired⟩ := (S.collar_boundary_complete hC hS short d).mp
      ⟨within, outside⟩
    refine ⟨⟨i, unpaired⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hi.symm⟩

omit hC hS short in
theorem collarChord_symmetric (i j : S.HexPort) :
    RS.alpha (S.collarOutput i) = S.collarOutput j ↔
      RS.alpha (S.collarOutput j) = S.collarOutput i := by
  constructor <;> intro he <;>
    simpa only [RS.alpha_involutive] using (congrArg RS.alpha he).symm

omit hC hS short in
theorem collarChord_irreflexive (i : S.HexPort) :
    RS.alpha (S.collarOutput i) ≠ S.collarOutput i :=
  RS.alpha_fixfree _

theorem collarChord_functional (i j l : S.HexPort)
    (hj : RS.alpha (S.collarOutput i) = S.collarOutput j)
    (hl : RS.alpha (S.collarOutput i) = S.collarOutput l) : j = l :=
  S.collarOutput_injective hC hS short (hj.symm.trans hl)

omit hC hS short in
/-- A chord's two endpoint observations come from one actual colouring. -/
theorem collarChord_colours {A : Type*} (c : RS.EdgeColoring A) (i j : S.HexPort)
    (he : RS.alpha (S.collarOutput i) = S.collarOutput j) :
    c (RS.edgeOf (S.collarOutput i)) = c (RS.edgeOf (S.collarOutput j)) := by
  rw [← he, RS.edge_alpha]

end
end Mettapedia.GraphTheory.FourColor.TubeSlab.ZigzagSlab
