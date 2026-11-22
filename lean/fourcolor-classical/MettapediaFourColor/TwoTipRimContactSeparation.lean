import MettapediaFourColor.TwoTipOuterDisk

/-!
# An induced hub quadrilateral forces repeated literal outer ports

Every edge from a rim vertex to the exterior is read in its complete
five- or six-valent star. At a single outer position the rim contacts
are consecutive or equal. A hub quadrilateral uses nonconsecutive rim
vertices, so its fourth vertex is read at two different outer positions.
-/
namespace FourColor.TwoTipRimContactSeparation

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open TwoTipHatChordSupply (rim boundary NoFour)
open TwoTipOuterIncidence (circuit slot kIndex extraAt tip incidentBefore incidentAfter)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

local notation "A" => rim N
local notation "P" => circuit N
local notation "B" => boundary N
local notation "R" => N.rotation
local notation "T" => TwoTipFourRecognition.triangular N

theorem covers (i : Fin 10) (v : V) (edge : G.Adj (A i) v)
    (away : v ≠ N.d.fst) (outer : ∀ j, v ≠ A j) :
    ∃ a : Fin 12, P a = v ∧ (i = incidentBefore N a ∨ i = incidentAfter N a) := by
  have hat (j : Fin 10) (atJ : v = B j) (contact : i = j ∨ i = j + 1) :
      ∃ a : Fin 12, P a = v ∧ (i = incidentBefore N a ∨ i = incidentAfter N a) := by
    obtain ⟨a,position⟩ := TwoTipOuterIncidence.slot_surjective (kIndex N) (.inl j)
    refine ⟨a,?_,?_⟩
    · simpa only [circuit,position,TwoTipOuterIncidence.label,Sum.elim_inl] using atJ.symm
    · simpa only [incidentBefore,incidentAfter,position,Sum.elim_inl,id_eq] using contact
  have left (atJ : v = B (i - 1)) :
      ∃ a : Fin 12, P a = v ∧ (i = incidentBefore N a ∨ i = incidentAfter N a) :=
    hat (i - 1) atJ (Or.inr (sub_add_cancel i 1).symm)
  have six (b : Bool) (atI : i = (if b then tip N else 0)) (degree : G.degree (A i) = 6) :
      ∃ a : Fin 12, P a = v ∧ (i = incidentBefore N a ∨ i = incidentAfter N a) := by
    rcases MixedRimStars.six_neighbours R N.d N.sphere.cyclic N.arity T i degree v edge with
        next | hub | previous | before | middle | after
    · exact (outer _ next).elim
    · exact (away hub).elim
    · exact (outer _ previous).elim
    · exact left before
    · obtain ⟨a,position⟩ := TwoTipOuterIncidence.slot_surjective (kIndex N) (.inr b)
      refine ⟨a,?_,Or.inl ?_⟩
      · simpa only [circuit,position,TwoTipOuterIncidence.label,Sum.elim_inr,← atI] using
          middle.symm
      · simpa only [incidentBefore,position,Sum.elim_inr] using atI
    · exact hat i after (Or.inl rfl)
  by_cases first : i = 0
  · exact six false first (by rw [first]; exact TwoTipOuterIncidence.first_six N)
  by_cases second : i = tip N
  · exact six true second (by rw [second]; exact TwoTipOuterIncidence.second_six N)
  have five := TwoTipOuterIncidence.five N i first second
  rcases MixedRimStars.five_neighbours R N.d N.sphere.cyclic N.arity T i five v edge with
      next | hub | previous | before | after
  · exact (outer _ next).elim
  · exact (away hub).elim
  · exact (outer _ previous).elim
  · exact left before
  · exact hat i after (Or.inl rfl)

private theorem one_slot (a : Fin 12) (i j : Fin 10)
    (first : i = incidentBefore N a ∨ i = incidentAfter N a)
    (last : j = incidentBefore N a ∨ j = incidentAfter N a) : i = j ∨ G.Adj (A i) (A j) := by
  cases q : slot (kIndex N) a with
  | inr b =>
    simp only [incidentBefore,incidentAfter,q,Sum.elim_inr,or_self] at first last
    exact Or.inl (first.trans last.symm)
  | inl d =>
    simp only [incidentBefore,incidentAfter,q,Sum.elim_inl,id_eq] at first last
    have near : G.Adj (A d) (A (d + 1)) :=
      (FiveRimAnnulus.base R N.d N.sphere.cyclic N.arity T d).adj
    rcases first with rfl | rfl <;> rcases last with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr near
    · exact Or.inr near.symm
    · exact Or.inl rfl

theorem induced_four_collision (C : cycleGraph 4 ↪g G) (atHub : C 0 = N.d.fst) :
    ∃ a b : Fin 12, a ≠ b ∧ P a = C 2 ∧ P b = C 2 := by
  have atOne : G.Adj N.d.fst (C 1) := atHub ▸ C.map_adj_iff.mpr (by decide)
  have atThree : G.Adj N.d.fst (C 3) := atHub ▸ C.map_adj_iff.mpr (by decide)
  obtain ⟨i,first⟩ := WheelNeighborhood.covers R N.d N.sphere.cyclic N.arity atOne
  obtain ⟨j,last⟩ := WheelNeighborhood.covers R N.d N.sphere.cyclic N.arity atThree
  change A i = C 1 at first
  change A j = C 3 at last
  have away : C 2 ≠ N.d.fst := by
    rw [← atHub]
    exact fun same => (by decide : (2 : Fin 4) ≠ 0) (C.injective same)
  have exterior (k : Fin 10) : C 2 ≠ A k := by
    intro same
    have edge : G.Adj (C 0) (C 2) := by
      rw [atHub,same]
      exact WheelNeighborhood.adjacent R N.d k
    exact (by decide : ¬ (cycleGraph 4).Adj 0 2) (C.map_adj_iff.mp edge)
  have fromFirst : G.Adj (A i) (C 2) := by rw [first]; exact C.map_adj_iff.mpr (by decide)
  have fromLast : G.Adj (A j) (C 2) := by rw [last]; exact C.map_adj_iff.mpr (by decide)
  obtain ⟨a,atA,readA⟩ := covers N i (C 2) fromFirst away exterior
  obtain ⟨b,atB,readB⟩ := covers N j (C 2) fromLast away exterior
  refine ⟨a,b,?_,atA,atB⟩
  rintro rfl
  rcases one_slot N a i j readA readB with same | edge
  · exact (by decide : (1 : Fin 4) ≠ 3)
      (C.injective (first.symm.trans ((congrArg A same).trans last)))
  · rw [first,last] at edge
    exact (by decide : ¬ (cycleGraph 4).Adj 1 3) (C.map_adj_iff.mp edge)

theorem noFour_of_injective (injective : Function.Injective P) : NoFour N := by
  rintro ⟨C,atHub⟩
  obtain ⟨a,b,diff,first,last⟩ := induced_four_collision N C atHub
  exact diff (injective (first.trans last.symm))

end
end FourColor.TwoTipRimContactSeparation
