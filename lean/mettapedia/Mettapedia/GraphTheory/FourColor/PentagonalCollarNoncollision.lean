import Mettapedia.GraphTheory.FourColor.PentagonalCollarClosing

/-!
# The exact vertex identifications of a stopped collar

Five/six facial closure and the complete old boundary derive freshness and
exclude nonadjacent collisions. The only equal candidate vertices are the
adjacent pairs joined by pentagons. This is the vertex quotient needed for
the changed collar; its complete polygon and reduction are separate.
-/

namespace Mettapedia.GraphTheory.FourColor.TubeSlab.ZigzagSlab

open ZigzagRing PhysicalForkCodeFaces GoertzelV24HexFaceRungType
open GoertzelV24RotationCutDartDecomposition
open Fin.NatCast

noncomputable section
universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : ℕ} [NeZero k]
  {inner : V → Prop} (S : ZigzagSlab RS k inner)
  (hC : Cubic3 RS) (hS : S.RotationCompatible)
  (short : ∀ i : Fin k, (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5 ∨
    (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 6)

include hC hS

private theorem six_second_edge (i : Fin k)
    (hh : (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 6) :
    RS.alpha (RS.rho (S.collarMiddle i)) =
      RS.rho (RS.rho (S.collarInput (i + 1))) := by
  have close := (faceOrbit_isCycleOn RS (S.ι (.inr (.inr i)))).pow_card_apply
    (RS.mem_faceOrbit_self (S.ι (.inr (.inr i))))
  rw [hh] at close
  have old := S.output_three_steps hS (i + 1)
  simp only [add_sub_cancel_right] at old
  have three : (RS.phi ^ 3) (S.ι (.inr (.inr i))) = S.collarInput (i + 1) := by
    apply (RS.phi ^ 3).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    exact close.trans old.symm
  change RS.rho (RS.alpha (RS.rho (S.collarMiddle i))) =
    S.collarInput (i + 1) at three
  simpa only [hC.cube] using
    congrArg (fun d => RS.rho (RS.rho d)) three

include short

theorem short_collarMiddle_ne_output (i j : Fin k) :
    S.collarMiddle i ≠ S.ι (.inr (.inr j)) := by
  intro he
  rcases short i with hp | hh
  · have join := S.pentagonal_collar_join hS i hp
    apply S.collarInput_outside (i + 1)
    rw [← join, he, RS.vert_rho]
    exact S.slab_inner' _
  · have edge := S.six_second_edge hC hS i hh
    rw [he, hS] at edge
    change RS.alpha (S.ι (.inl (.inl (j, true)))) = _ at edge
    rw [S.alpha_interior] at edge
    have hin := S.slab_inner' (.inl (flip k (.inl (j, true))))
    rw [edge, RS.vert_rho, RS.vert_rho] at hin
    exact S.collarInput_outside (i + 1) hin

/-- The complete old cut excludes a return into the old shore, even at stops. -/
theorem short_collarMiddle_outside (i : Fin k) :
    ¬ S.inner' (RS.vertOf (S.collarMiddle i)) := by
  intro hi
  let b : BoundaryDart RS S.inner' := ⟨⟨S.collarMiddle i, hi⟩, by
    simpa only [collarMiddle, RS.alpha_involutive, RS.vert_rho] using
      S.collarInput_outside i⟩
  obtain ⟨j, hj⟩ := S.outPort_surjective b
  exact S.short_collarMiddle_ne_output hC hS short i j
    (congrArg (fun b : BoundaryDart RS S.inner' => b.1.1) hj).symm

private theorem short_input_ne_rotate (i j : Fin k) :
    S.collarInput i ≠ RS.rho (S.collarInput j) := by
  intro he
  have hm := congrArg RS.alpha he
  change RS.alpha (RS.alpha (S.ι (.inr (.inr i)))) = S.collarMiddle j at hm
  rw [RS.alpha_involutive] at hm
  exact S.short_collarMiddle_ne_output hC hS short j i hm.symm

theorem short_collarInput_vertex_injective :
    Function.Injective (fun i => RS.vertOf (S.collarInput i)) := by
  intro i j he
  rcases hC.fiber (S.collarInput i) (S.collarInput j) he.symm with hd | hd | hd
  · exact S.collarInput_injective hd.symm
  · exact (S.short_input_ne_rotate hC hS short j i hd).elim
  · have hr := congrArg RS.rho hd
    rw [hC.cube] at hr
    exact (S.short_input_ne_rotate hC hS short i j hr.symm).elim

omit hC hS short in
private theorem short_middle_ne_input (i j : Fin k) :
    S.collarMiddle i ≠ S.collarInput j := by
  intro he
  have hout : ¬ S.inner' (RS.vertOf (RS.alpha (S.collarMiddle i))) := by
    simpa only [collarMiddle, RS.alpha_involutive, RS.vert_rho] using
      S.collarInput_outside i
  rw [he] at hout
  apply hout
  simpa only [collarInput, RS.alpha_involutive] using S.slab_inner' (.inr (.inr j))

private theorem short_middle_ne_rotate (i j : Fin k) :
    S.collarMiddle i ≠ RS.rho (S.collarMiddle j) := by
  intro he
  rcases short j with hp | hh
  · exact S.short_middle_ne_input i (j + 1)
      (he.trans (S.pentagonal_collar_join hS j hp))
  · have edge : RS.rho (S.collarInput i) =
        RS.rho (RS.rho (S.collarInput (j + 1))) := by
      calc
        RS.rho (S.collarInput i) = RS.alpha (S.collarMiddle i) := by
          simp only [collarMiddle, RS.alpha_involutive]
        _ = RS.alpha (RS.rho (S.collarMiddle j)) := congrArg RS.alpha he
        _ = _ := S.six_second_edge hC hS j hh
    exact S.short_input_ne_rotate hC hS short i (j + 1) (RS.rho.injective edge)

theorem short_collarMiddle_vertex_injective :
    Function.Injective (fun i => RS.vertOf (S.collarMiddle i)) := by
  intro i j he
  rcases hC.fiber (S.collarMiddle i) (S.collarMiddle j) he.symm with hd | hd | hd
  · exact S.collarMiddle_injective hd.symm
  · exact (S.short_middle_ne_rotate hC hS short j i hd).elim
  · have hr := congrArg RS.rho hd
    rw [hC.cube] at hr
    exact (S.short_middle_ne_rotate hC hS short i j hr.symm).elim

private theorem reflection_no_pentagon (i j : Fin k)
    (he : S.collarMiddle j = RS.rho (S.collarInput i)) :
    (RS.faceOrbit (S.ι (.inr (.inr j)))).card ≠ 5 := by
  intro hp
  have join := S.pentagonal_collar_join hS j hp
  rw [he] at join
  have hr := congrArg RS.rho join
  rw [hC.cube] at hr
  exact S.short_input_ne_rotate hC hS short i (j + 1) hr

private theorem short_reflection_step (i j : Fin k)
    (he : S.collarMiddle j = RS.rho (S.collarInput i)) :
    S.collarMiddle (j - 1) = RS.rho (S.collarInput (i + 1)) := by
  have hs := S.collarReflection_symm i j he
  have hi := S.six_second_edge hC hS i
    ((short i).resolve_left (S.reflection_no_pentagon hC hS short j i hs))
  rw [hs] at hi
  rcases short (j - 1) with hp | hh
  · have join := S.pentagonal_collar_join hS (j - 1) hp
    simp only [sub_add_cancel] at join
    have hj : S.collarMiddle (j - 1) =
        RS.rho (RS.rho (S.collarInput j)) := by
      simpa only [hC.cube] using congrArg (fun d => RS.rho (RS.rho d)) join
    have edge : RS.rho (S.collarInput (j - 1)) =
        RS.rho (RS.rho (S.collarInput (i + 1))) := by
      calc
        RS.rho (S.collarInput (j - 1)) = RS.alpha (S.collarMiddle (j - 1)) := by
          simp only [collarMiddle, RS.alpha_involutive]
        _ = RS.alpha (RS.rho (RS.rho (S.collarInput j))) := congrArg RS.alpha hj
        _ = _ := hi
    exact (S.short_input_ne_rotate hC hS short (j - 1) (i + 1)
      (RS.rho.injective edge)).elim
  · have hj := congrArg RS.alpha (S.six_second_edge hC hS (j - 1) hh)
    simp only [RS.alpha_involutive, sub_add_cancel] at hj
    exact RS.rho.injective (hj.trans hi)

private theorem short_reflection_impossible (i j : Fin k) :
    S.collarMiddle j ≠ RS.rho (S.collarInput i) := by
  have hn : ∀ n : ℕ, ∀ a : Fin k,
      S.collarMiddle (a + (↑n : Fin k)) ≠ RS.rho (S.collarInput a) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      intro a he
      simp only [Nat.cast_zero, add_zero] at he
      exact RS.alpha_fixfree (RS.rho (S.collarInput a)) he
    | one =>
      intro a he
      simp only [Nat.cast_one] at he
      have hs := S.collarReflection_symm a (a + 1) he
      have edge := S.six_second_edge hC hS a
        ((short a).resolve_left (S.reflection_no_pentagon hC hS short (a + 1) a hs))
      rw [hs] at edge
      exact RS.alpha_fixfree (RS.rho (RS.rho (S.collarInput (a + 1)))) edge
    | more n ih _ =>
      intro a he
      have hs := S.short_reflection_step hC hS short a (a + (↑(n + 2) : Fin k)) he
      apply ih (a + 1)
      have htwo : (2 : Fin k) - 1 = 1 := by
        rw [← one_add_one_eq_two, add_sub_cancel_right]
      convert hs using 1
      simp [Nat.cast_add, add_sub_assoc, add_comm, add_left_comm, htwo]
  simpa only [Fin.cast_val_eq_self, add_sub_cancel] using hn (j - i).val i

/-- Every mixed vertex collision is precisely the adjacent pentagonal join. -/
theorem short_collar_mixed_iff (i j : Fin k) :
    RS.vertOf (S.collarMiddle j) = RS.vertOf (S.collarInput i) ↔
      i = j + 1 ∧ (RS.faceOrbit (S.ι (.inr (.inr j)))).card = 5 := by
  constructor
  · intro hv
    rcases hC.fiber (S.collarInput i) (S.collarMiddle j) hv with hd | hd | hd
    · exact (S.short_middle_ne_input j i hd).elim
    · exact (S.short_reflection_impossible hC hS short i j hd).elim
    · rcases short j with hp | hh
      · have join := S.pentagonal_collar_join hS j hp
        rw [hd, hC.cube] at join
        exact ⟨S.collarInput_injective join, hp⟩
      · have edge := S.six_second_edge hC hS j hh
        rw [hd, hC.cube] at edge
        have hin : S.inner' (RS.vertOf (RS.alpha (S.collarInput i))) := by
          simpa only [collarInput, RS.alpha_involutive] using
            S.slab_inner' (.inr (.inr i))
        rw [edge, RS.vert_rho, RS.vert_rho] at hin
        exact (S.collarInput_outside (j + 1) hin).elim
  · rintro ⟨rfl, hp⟩
    exact S.pentagonal_collar_vertex_join hS j hp

omit hC hS short in
/-- The vertex relation is read from original face sizes and cyclic indices. -/
def collarIdentified : Vtx k → Vtx k → Prop
  | .inl i, .inl j => i = j
  | .inr i, .inr j => i = j
  | .inr i, .inl j => j = i + 1 ∧ (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5
  | .inl i, .inr j => i = j + 1 ∧ (RS.faceOrbit (S.ι (.inr (.inr j)))).card = 5

/-- No unlisted vertex collisions need to be supplied as guards. -/
theorem collarVertex_eq_iff_identified (v w : Vtx k) :
    S.collarVertex v = S.collarVertex w ↔ S.collarIdentified v w := by
  cases v with
  | inl i =>
    cases w with
    | inl j => exact (S.short_collarInput_vertex_injective hC hS short).eq_iff
    | inr j => exact eq_comm.trans (S.short_collar_mixed_iff hC hS short i j)
  | inr i =>
    cases w with
    | inl j => exact S.short_collar_mixed_iff hC hS short j i
    | inr j => exact (S.short_collarMiddle_vertex_injective hC hS short).eq_iff

/-- Both candidate types are outside the whole retained shore. -/
theorem short_collarVertex_outside (v : Vtx k) :
    ¬ S.inner' (S.collarVertex v) := by
  cases v with
  | inl i => exact S.collarInput_outside i
  | inr i => exact S.short_collarMiddle_outside hC hS short i

end
end Mettapedia.GraphTheory.FourColor.TubeSlab.ZigzagSlab
