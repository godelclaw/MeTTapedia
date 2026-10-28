import MettapediaFourColor.JointComponentUpdateObstruction

/-!
# The same two physical switches give different boundary answers

The two exteriors initially have equal boundary words, equal complete
partial core fields, and equal connectivity for every colour pair. The
fixed program switches the zero/two component at port zero, then the
one/two component at port one. Both histories retain actual whole-component
witnesses. Their final colour at port three differs.

The intermediate one-hole colourings are still blocked. This is a failed
exact observer update, not a failure of the strip's reducibility.
-/

namespace FourColor.JointComponentUpdateHistory

open Color SimpleGraph JointComponentUpdateObstruction
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 16384

def finalValuesA : Fin 15 → Color :=
  ![c1,c2,c0,c1,c2,c1,c0,c3,c2,c0,c3,c0,c2,c0,c3]
def finalFieldA : partialA.Coloring Color :=
  .mk (fun v => finalValuesA ((9 : Fin 15).succAbove v))
    (fun {u v} edge => (by decide +kernel : ∀ u v, partialA.Adj u v →
      finalValuesA ((9 : Fin 15).succAbove u) ≠
        finalValuesA ((9 : Fin 15).succAbove v)) u v edge)
private def chainA : List (Fin 14) := [1,0,8,0,1]
private theorem checkedA :
    1 ∈ chainA ∧ chainA.IsChain partialA.Adj ∧
      (∀ x ∈ chainA, fieldA true x=c1 ∨ fieldA true x=c2) ∧
      (∀ x ∈ chainA, ∀ y, partialA.Adj x y →
        (fieldA true y=c1 ∨ fieldA true y=c2) → y ∈ chainA) := by
  decide +kernel

noncomputable def secondStepA : Step (fieldA true) finalFieldA := by
  let K := ((fieldA true).bicoloredSubgraph c1 c2).connectedComponentMk
    ⟨1,Or.inl (by decide +kernel)⟩
  have same : (fieldA true).swapOnKempeComponent c1 c2 K = finalFieldA := by
    apply DFunLike.ext
    intro v
    rw [(fieldA true).swap_apply_of_chain c1 c2 K chainA
      checkedA.2.1 checkedA.2.2.1 checkedA.2.2.2 checkedA.1
      ((fieldA true).mem_kempeComponentSet_self (Or.inl (by decide +kernel))) v]
    exact (by decide +kernel : ∀ v, (if v ∈ chainA then
      Equiv.swap c1 c2 (fieldA true v) else fieldA true v) = finalFieldA v) v
  exact cast (congrArg (Step (fieldA true)) same)
    (Step.switch (fieldA true) c1 c2 K)

noncomputable def historyA : History (fieldA false) finalFieldA :=
  .cons physicalStepA (.cons secondStepA (.refl _))
theorem lengthA : historyA.length = 2 := rfl

theorem sees_all_coloursA : ∀ after c, ∃ v : Fin 14,
    graphA.Adj 9 ((9 : Fin 15).succAbove v) ∧ fieldA after v=c := by
  decide +kernel

theorem no_literal_restoreA (after : Bool) :
    ¬ ∃ whole : graphA.Coloring Color, ∀ v : Fin 14,
      whole ((9 : Fin 15).succAbove v) = fieldA after v := by
  rintro ⟨whole,agree⟩
  obtain ⟨v,edge,hit⟩ := sees_all_coloursA after (whole 9)
  exact whole.valid edge ((agree v).trans hit).symm

def finalBoundaryA (i : Fin 9) : Color :=
  finalFieldA ⟨i.val,by have := i.isLt; omega⟩

def finalValuesB : Fin 16 → Color :=
  ![c1,c2,c0,c2,c1,c2,c0,c3,c2,c0,c3,c0,c1,c0,c3,c1]
def finalFieldB : partialB.Coloring Color :=
  .mk (fun v => finalValuesB ((9 : Fin 16).succAbove v))
    (fun {u v} edge => (by decide +kernel : ∀ u v, partialB.Adj u v →
      finalValuesB ((9 : Fin 16).succAbove u) ≠
        finalValuesB ((9 : Fin 16).succAbove v)) u v edge)
private def chainB : List (Fin 15) := [1,0,8,0,1,14,3,4,5,11,5,4,3,14,1]
private theorem checkedB :
    1 ∈ chainB ∧ chainB.IsChain partialB.Adj ∧
      (∀ x ∈ chainB, fieldB true x=c1 ∨ fieldB true x=c2) ∧
      (∀ x ∈ chainB, ∀ y, partialB.Adj x y →
        (fieldB true y=c1 ∨ fieldB true y=c2) → y ∈ chainB) := by
  decide +kernel

noncomputable def secondStepB : Step (fieldB true) finalFieldB := by
  let K := ((fieldB true).bicoloredSubgraph c1 c2).connectedComponentMk
    ⟨1,Or.inl (by decide +kernel)⟩
  have same : (fieldB true).swapOnKempeComponent c1 c2 K = finalFieldB := by
    apply DFunLike.ext
    intro v
    rw [(fieldB true).swap_apply_of_chain c1 c2 K chainB
      checkedB.2.1 checkedB.2.2.1 checkedB.2.2.2 checkedB.1
      ((fieldB true).mem_kempeComponentSet_self (Or.inl (by decide +kernel))) v]
    exact (by decide +kernel : ∀ v, (if v ∈ chainB then
      Equiv.swap c1 c2 (fieldB true v) else fieldB true v) = finalFieldB v) v
  exact cast (congrArg (Step (fieldB true)) same)
    (Step.switch (fieldB true) c1 c2 K)

noncomputable def historyB : History (fieldB false) finalFieldB :=
  .cons physicalStepB (.cons secondStepB (.refl _))
theorem lengthB : historyB.length = 2 := rfl

theorem sees_all_coloursB : ∀ after c, ∃ v : Fin 15,
    graphB.Adj 9 ((9 : Fin 16).succAbove v) ∧ fieldB after v=c := by
  decide +kernel

theorem no_literal_restoreB (after : Bool) :
    ¬ ∃ whole : graphB.Coloring Color, ∀ v : Fin 15,
      whole ((9 : Fin 16).succAbove v) = fieldB after v := by
  rintro ⟨whole,agree⟩
  obtain ⟨v,edge,hit⟩ := sees_all_coloursB after (whole 9)
  exact whole.valid edge ((agree v).trans hit).symm

def finalBoundaryB (i : Fin 9) : Color :=
  finalFieldB ⟨i.val,by have := i.isLt; omega⟩

theorem different_output : finalBoundaryA 3 ≠ finalBoundaryB 3 := by decide +kernel

/-- No exact boundary answer for this fixed two-switch program can factor
through the initial observations, although they retain the whole core field. -/
theorem no_two_step_boundary_update :
    ¬ ∃ run : Observation → (Fin 9 → Color),
      run (observeA false) = finalBoundaryA ∧
        run (observeB false) = finalBoundaryB := by
  rintro ⟨run,left,right⟩
  have same := left.symm.trans ((congrArg run same_observation).trans right)
  exact different_output (congrFun same 3)

/-- Geometry, unchanged prescribed strip stars, both actual histories and
the failed observation factorization belong to the same two witnesses. -/
theorem physical_two_step_counterexample :
    (SimpleGraphBridge.rotationHypermap rotationA).Planar ∧
    (SimpleGraphBridge.rotationHypermap rotationB).Planar ∧
    (∀ i : Fin 5, (starsA (core i)).map Fin.castSucc = starsB (core i).castSucc) ∧
    (∀ i, (starsA (core i)).length = if i=0 ∨ i=4 then 5 else 6) ∧
    Nonempty (History (fieldA false) finalFieldA) ∧
    Nonempty (History (fieldB false) finalFieldB) ∧
    observeA false = observeB false ∧ finalBoundaryA 3 ≠ finalBoundaryB 3 ∧
    ¬ (∃ run : Observation → (Fin 9 → Color),
      run (observeA false) = finalBoundaryA ∧
        run (observeB false) = finalBoundaryB) :=
  ⟨planarA,planarB,same_core_stars,core_profile.2,⟨historyA⟩,⟨historyB⟩,
    same_observation,different_output,no_two_step_boundary_update⟩

end FourColor.JointComponentUpdateHistory
