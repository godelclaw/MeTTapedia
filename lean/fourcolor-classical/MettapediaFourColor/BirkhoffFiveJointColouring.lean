import MettapediaFourColor.BirkhoffFiveBasis
import MettapediaFourColor.GraphTraceSymmetry
import MettapediaFourColor.GraphTraceAlignment

/-!
# Complete five-port compatibility from the six Birkhoff cap contracts

Five complete paired-port colourings and one complete cone colouring on
each shore supply the reference basis. Kempe closure then chooses one
common trace, and one palette translation aligns the whole witnesses.
No global minimality, cap admission or favourable shared field is assumed.
-/
namespace FourColor.BirkhoffFiveJointColouring

open BirkhoffFiveBasis KempeBoundarySplit

noncomputable section

def View (P : List Color → Prop) (backward : Bool) (et : List Color) : Prop :=
  if backward then P et.reverse else P et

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

/-- The cap contracts supply actual traces for all six reference programs. -/
theorem supported (backward : Bool)
    (cycle : ∀ i, G.Adj (ports i) (ports (i + 1)))
    (cone : G.Coloring Color) (apex : Color) (avoids : ∀ i, cone (ports i) ≠ apex)
    (pairs : Fin 5 → G.Coloring Color)
    (equal : ∀ i, pairs i (ports i) = pairs i (ports (i + 2))) (i : Fin 6) :
    ∃ et : List Color, et.length = 4 ∧
      View (GraphTrace G (List.ofFn ports)) backward (completeTrace et) ∧
      Ctree.mem (cpcolor (basis i)) (evenize et) = true := by
  by_cases small : i.val < 5
  · let j : Fin 5 := ⟨i.val,small⟩
    have index : j.castSucc = i := Fin.ext rfl
    let root := pairRoot backward j
    let k := pairs root
    let c : Fin 5 → Color := fun x => k (ports x)
    have hit := pair_accept backward j c (proper G ports cycle k) (equal root)
    rw [index] at hit
    refine ⟨(boundaryTrace backward c).dropLast,size backward c,?_,hit⟩
    rw [full]
    exact member G ports backward k
  · have last : i = 5 := Fin.ext (by have bound := i.isLt; omega)
    subst i
    let c : Fin 5 → Color := fun x => cone (ports x)
    have hit := cone_accept backward c (proper G ports cycle cone) ⟨apex,avoids⟩
    refine ⟨(boundaryTrace backward c).dropLast,size backward c,?_,hit⟩
    rw [full]
    exact member G ports backward cone

theorem basis_witness (backward : Bool)
    (cycle : ∀ i, G.Adj (ports i) (ports (i + 1)))
    (cone : G.Coloring Color) (apex : Color) (avoids : ∀ i, cone (ports i) ≠ apex)
    (pairs : Fin 5 → G.Coloring Color)
    (equal : ∀ i, pairs i (ports i) = pairs i (ports (i + 2))) :
    BirkhoffJointBoundary.BasisWitness 4 checkBasis
      (View (GraphTrace G (List.ofFn ports)) backward) := by
  intro tree checked
  obtain ⟨t,inside,disjoint⟩ := List.any_eq_true.mp checked
  obtain ⟨cp,present,rfl⟩ := List.mem_map.mp inside
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
  obtain ⟨et,length,witness,hit⟩ := supported G ports backward cycle cone apex avoids pairs equal i
  exact ⟨et,length,witness,Ctree.mem_eq_false_of_disjoint disjoint hit⟩

/-- The chosen witnesses agree at all five actual ports simultaneously. -/
theorem compatible {W : Type*} (H : SimpleGraph W) (other : Fin 5 → W)
    (left : KempeClosed (GraphTrace G (List.ofFn ports)))
    (right : KempeClosed (GraphTrace H (List.ofFn other)))
    (leftCycle : ∀ i, G.Adj (ports i) (ports (i + 1)))
    (rightCycle : ∀ i, H.Adj (other i) (other (i + 1)))
    (aCone : G.Coloring Color) (aApex : Color) (aAvoid : ∀ i, aCone (ports i) ≠ aApex)
    (aPairs : Fin 5 → G.Coloring Color)
    (aEqual : ∀ i, aPairs i (ports i) = aPairs i (ports (i + 2)))
    (bCone : H.Coloring Color) (bApex : Color) (bAvoid : ∀ i, bCone (other i) ≠ bApex)
    (bPairs : Fin 5 → H.Coloring Color)
    (bEqual : ∀ i, bPairs i (other i) = bPairs i (other (i + 2))) :
    ∃ a : G.Coloring Color, ∃ b : H.Coloring Color, ∀ i, a (ports i) = b (other i) := by
  have closedLeft : KempeClosed (View (GraphTrace G (List.ofFn ports)) false) := left
  have closedRight : KempeClosed (View (GraphTrace H (List.ofFn other)) true) :=
    KempeBoundaryReflection.closed_reflected right
  obtain ⟨et,atA,atB⟩ := BirkhoffJointBoundary.joint (n := 3) 10 checked
    (View (GraphTrace G (List.ofFn ports)) false)
    (View (GraphTrace H (List.ofFn other)) true) closedLeft closedRight
    (basis_witness G ports false leftCycle aCone aApex aAvoid aPairs aEqual)
    (basis_witness H other true rightCycle bCone bApex bAvoid bPairs bEqual)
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
end FourColor.BirkhoffFiveJointColouring
