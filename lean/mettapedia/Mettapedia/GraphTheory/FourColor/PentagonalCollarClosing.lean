import Mettapedia.GraphTheory.FourColor.HexagonalCollarProgress

/-!
# Exact pentagonal closing at an embedded corridor

A five-dart output face does not give another equal-width alternating row.
Its two exterior steps meet the next incoming candidate at the same vertex.
The equality is forced by the original facial return and retains the exact
rotation slot. This identifies the local defect that a stopped-collar
construction must retain; it does not make that collar reducible.
-/

namespace Mettapedia.GraphTheory.FourColor.TubeSlab.ZigzagSlab

open ZigzagRing PhysicalForkCodeFaces GoertzelV24HexFaceRungType

noncomputable section
universe u
variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : ℕ} [NeZero k]
  {inner : V → Prop} (S : ZigzagSlab RS k inner)

variable (hS : S.RotationCompatible)
include hS

/-- The two exterior steps of a pentagon meet the next original cut mate. -/
theorem pentagonal_collar_two_steps (i : Fin k)
    (hp : (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5) :
    (RS.phi ^ 2) (S.ι (.inr (.inr i))) = S.collarInput (i + 1) := by
  have close := (faceOrbit_isCycleOn RS (S.ι (.inr (.inr i)))).pow_card_apply
    (RS.mem_faceOrbit_self (S.ι (.inr (.inr i))))
  rw [hp] at close
  have old := S.output_three_steps hS (i + 1)
  simp only [add_sub_cancel_right] at old
  apply (RS.phi ^ 3).injective
  rw [← Equiv.Perm.mul_apply, ← pow_add]
  exact close.trans old.symm

/-- The collision records the actual dart slot, not only equal vertices. -/
theorem pentagonal_collar_join (i : Fin k)
    (hp : (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5) :
    RS.rho (S.collarMiddle i) = S.collarInput (i + 1) := by
  have h := S.pentagonal_collar_two_steps hS i hp
  change RS.rho (S.collarMiddle i) = S.collarInput (i + 1) at h
  exact h

/-- Five/six face data makes this exact closing equation a pentagon test. -/
theorem pentagonal_iff_collar_join (i : Fin k)
    (short : (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5 ∨
      (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 6) :
    (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5 ↔
      RS.rho (S.collarMiddle i) = S.collarInput (i + 1) := by
  constructor
  · exact S.pentagonal_collar_join hS i
  · intro join
    rcases short with hp | hh
    · exact hp
    · have old := S.output_three_steps hS (i + 1)
      simp only [add_sub_cancel_right] at old
      have two : (RS.phi ^ 2) (S.ι (.inr (.inr i))) = S.collarInput (i + 1) := join
      have close : (RS.phi ^ 5) (S.ι (.inr (.inr i))) = S.ι (.inr (.inr i)) := by
        calc
          (RS.phi ^ 5) (S.ι (.inr (.inr i))) =
              (RS.phi ^ 3) ((RS.phi ^ 2) (S.ι (.inr (.inr i)))) := by
                rw [← Equiv.Perm.mul_apply, ← pow_add]
          _ = _ := by rw [two]; exact old
      have div := (faceOrbit_isCycleOn RS (S.ι (.inr (.inr i)))).pow_apply_eq
        (RS.mem_faceOrbit_self (S.ι (.inr (.inr i)))) |>.mp close
      norm_num [hh] at div

/-- Adjacent candidate names denote the same ambient vertex at the stop. -/
theorem pentagonal_collar_vertex_join (i : Fin k)
    (hp : (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5) :
    S.collarVertex (.inr i) = S.collarVertex (.inl (i + 1)) := by
  have h := congrArg RS.vertOf (S.pentagonal_collar_join hS i hp)
  simpa only [RS.vert_rho, collarVertex, collarBase] using h

/-- The unchanged equal-width candidate is impossible at every pentagonal seam. -/
theorem pentagonal_collar_not_injective (hp : S.PentagonalSeam) :
    ¬ Function.Injective S.collarVertex := by
  obtain ⟨i, hi⟩ := hp
  intro inj
  have := inj (S.pentagonal_collar_vertex_join hS i hi)
  cases this

/-- Every actual proper colouring couples these two edges at the joined
vertex. Separate possible colours at the two candidate names are insufficient. -/
theorem pentagonal_collar_colours {A : Type*} (c : RS.EdgeColoring A)
    (hC : Cubic3 RS) (i : Fin k)
    (hp : (RS.faceOrbit (S.ι (.inr (.inr i)))).card = 5) :
    c (RS.edgeOf (S.collarMiddle i)) ≠ c (RS.edgeOf (S.collarInput (i + 1))) := by
  have join := S.pentagonal_collar_join hS i hp
  have hv : RS.vertOf (S.collarInput (i + 1)) = RS.vertOf (S.collarMiddle i) := by
    simpa only [RS.vert_rho] using (congrArg RS.vertOf join).symm
  have hm : S.collarMiddle i ∈ RS.dartsAt (RS.vertOf (S.collarMiddle i)) := by
    simp [RotationSystem.dartsAt]
  have hn : S.collarInput (i + 1) ∈ RS.dartsAt (RS.vertOf (S.collarMiddle i)) := by
    simp [RotationSystem.dartsAt, hv]
  have hne : RS.edgeOf (S.collarMiddle i) ≠ RS.edgeOf (S.collarInput (i + 1)) := by
    intro he
    have hd := RS.edgeOf_injOn_dartsAt _ hm hn he
    exact hC.moves _ (join.trans hd.symm)
  exact c.valid (RS.edgeAdjacencyGraph_adj_of_mem_incidentEdges hne
    ((RS.mem_incidentEdges_iff).2 ⟨_, rfl, rfl⟩)
    ((RS.mem_incidentEdges_iff).2 ⟨_, rfl, hv⟩))

end
end Mettapedia.GraphTheory.FourColor.TubeSlab.ZigzagSlab
