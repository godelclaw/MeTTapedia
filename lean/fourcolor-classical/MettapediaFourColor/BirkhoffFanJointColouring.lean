import MettapediaFourColor.BirkhoffFanBasis
import MettapediaFourColor.BirkhoffFiveJointColouring

/-!
# Joint pentagonal colouring from the existing fan family

The five root-distinct whole fields and one cone field are used jointly.
The checked fan oracle supplies actual missing traces in either orientation.
Reference Birkhoff elimination selects compatible whole witnesses. No
paired-port field or global colouring minimality is required.
-/
namespace FourColor.BirkhoffFanJointColouring

open BirkhoffFiveBasis BirkhoffFiveJointColouring KempeBoundarySplit

noncomputable section

private theorem full (backward : Bool) (c : Fin 5 → Color) :
    completeTrace (boundaryTrace backward c).dropLast = boundaryTrace backward c := by
  have length : (boundaryTrace backward c).length = 5 := by
    cases backward <;> simp [boundaryTrace,length_trace]
  apply Hypermap.completeTrace_dropLast
  · intro empty
    have impossible := congrArg List.length empty
    rw [length] at impossible
    simp at impossible
  · cases backward <;> simp [boundaryTrace,List.sum_reverse,sum_trace]

private theorem size (backward : Bool) (c : Fin 5 → Color) :
    (boundaryTrace backward c).dropLast.length = 4 := by
  cases backward <;> simp [boundaryTrace,length_trace]

variable {V : Type*} (G : SimpleGraph V) (ports : Fin 5 → V)

private theorem member (backward : Bool) (k : G.Coloring Color) :
    View (GraphTrace G (List.ofFn ports)) backward
      (boundaryTrace backward (fun i => k (ports i))) := by
  cases backward <;> simp only [View,boundaryTrace,Bool.false_eq_true,ite_false,ite_true,
    List.reverse_reverse]
  all_goals exact ⟨k,by rw [List.map_ofFn]; rfl⟩

private theorem proper (cycle : ∀ i, G.Adj (ports i) (ports (i + 1)))
    (k : G.Coloring Color) : Proper (fun i => k (ports i)) :=
  ⟨k.valid (cycle 0),k.valid (cycle 1),k.valid (cycle 2),k.valid (cycle 3),k.valid (cycle 4)⟩

theorem basis_witness (backward : Bool)
    (cycle : ∀ i, G.Adj (ports i) (ports (i + 1)))
    (cone : G.Coloring Color) (apex : Color) (avoids : ∀ i, cone (ports i) ≠ apex)
    (fans : Fin 5 → G.Coloring Color)
    (distinct : ∀ i j, i ≠ j → fans i (ports i) ≠ fans i (ports j)) :
    BirkhoffJointBoundary.BasisWitness 4 BirkhoffFanBasis.checkBasis
      (View (GraphTrace G (List.ofFn ports)) backward) := by
  intro tree checked
  simp only [BirkhoffFanBasis.checkBasis,Bool.or_eq_true] at checked
  rcases checked with fan | conical
  · obtain ⟨bit,inside,hit⟩ := List.any_eq_true.mp fan
    obtain ⟨root,rfl⟩ := List.mem_ofFn.mp inside
    change BirkhoffFanBasis.missing tree root = true at hit
    let actual : Fin 5 := if backward then -root else root
    let k := fans actual
    let c : Fin 5 → Color := fun i => k (ports i)
    have absent := (of_decide_eq_true hit) backward c (proper G ports cycle k)
      (distinct actual)
    refine ⟨(boundaryTrace backward c).dropLast,size backward c,?_,absent⟩
    rw [full]
    exact member G ports backward k
  · let c : Fin 5 → Color := fun i => cone (ports i)
    have absent := (of_decide_eq_true conical) backward c (proper G ports cycle cone)
      ⟨apex,avoids⟩
    refine ⟨(boundaryTrace backward c).dropLast,size backward c,?_,absent⟩
    rw [full]
    exact member G ports backward cone

theorem compatible {W : Type*} (H : SimpleGraph W) (other : Fin 5 → W)
    (left : KempeClosed (GraphTrace G (List.ofFn ports)))
    (right : KempeClosed (GraphTrace H (List.ofFn other)))
    (leftCycle : ∀ i, G.Adj (ports i) (ports (i + 1)))
    (rightCycle : ∀ i, H.Adj (other i) (other (i + 1)))
    (aCone : G.Coloring Color) (aApex : Color) (aAvoid : ∀ i, aCone (ports i) ≠ aApex)
    (aFans : Fin 5 → G.Coloring Color)
    (aDistinct : ∀ i j, i ≠ j → aFans i (ports i) ≠ aFans i (ports j))
    (bCone : H.Coloring Color) (bApex : Color) (bAvoid : ∀ i, bCone (other i) ≠ bApex)
    (bFans : Fin 5 → H.Coloring Color)
    (bDistinct : ∀ i j, i ≠ j → bFans i (other i) ≠ bFans i (other j)) :
    ∃ a : G.Coloring Color, ∃ b : H.Coloring Color, ∀ i, a (ports i) = b (other i) := by
  have closedLeft : KempeClosed (View (GraphTrace G (List.ofFn ports)) false) := left
  have closedRight : KempeClosed (View (GraphTrace H (List.ofFn other)) true) :=
    KempeBoundaryReflection.closed_reflected right
  obtain ⟨et,atA,atB⟩ := BirkhoffJointBoundary.joint (n := 3) 10 BirkhoffFanBasis.checked
    (View (GraphTrace G (List.ofFn ports)) false)
    (View (GraphTrace H (List.ofFn other)) true) closedLeft closedRight
    (basis_witness G ports false leftCycle aCone aApex aAvoid aFans aDistinct)
    (basis_witness H other true rightCycle bCone bApex bAvoid bFans bDistinct)
  obtain ⟨a,atA⟩ := atA
  have rightTrace : GraphTrace H (List.ofFn other) et := by
    simpa only [View,ite_true,List.reverse_reverse] using atB
  obtain ⟨b,atB⟩ := rightTrace
  obtain ⟨aligned,agrees⟩ := GraphTraceAlignment.align (List.ofFn other) b
    ((List.ofFn ports).map a) (by simp) (atB.symm.trans atA)
  have pointwise : (fun i => aligned (other i)) = (fun i => a (ports i)) :=
    List.ofFn_injective (by simpa only [List.map_ofFn,Function.comp_def] using agrees)
  exact ⟨a,aligned,fun i => (congrFun pointwise i).symm⟩

end
end FourColor.BirkhoffFanJointColouring
