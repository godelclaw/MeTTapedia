import MettapediaFourColor.StraightThreeDisk
import MettapediaFourColor.StraightFlanks

/-!
# The two outside contacts force a third

Let A and B be adjacent pentagons private to distinct sevens. If
a third pentagon P touches A, B and their two sevens, its remaining
neighbour is high. In fact P sits on a path of three high vertices.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}

include geo
theorem no_four {q : W} (dp : G.degree p = 5)
    (pa : G.Adj p a) (pb : G.Adj p b) (ab : G.Adj a b)
    (pq : G.Adj p q) (aq : G.Adj a q) (bq : G.Adj b q) : False := by
  obtain ⟨r,row,rfl⟩ := RimAt.around geo dp pa
  obtain ⟨i,rfl⟩ := row.covers pb
  obtain ⟨j,rfl⟩ := row.covers pq
  have e := (rim_adj geo row 0 i).mp ab
  have f := (rim_adj geo row 0 j).mp aq
  have g := (rim_adj geo row i j).mp bq
  have impossible : ∀ i j : Fin 5, (0+1 = i ∨ i+1 = 0) →
      (0+1 = j ∨ j+1 = 0) → (i+1 = j ∨ j+1 = i) → False := by decide
  exact impossible i j e f g

theorem facing (dp : G.degree p = 5) (da : G.degree a = 5) (db : G.degree b = 5)
    (dh : G.degree h = 7) (dk : G.degree k = 7)
    (turn : Corner R p b a) (ph : G.Adj p h) (pk : G.Adj p k)
    (ah : G.Adj a h) (bk : G.Adj b k) :
    ∃ x, RimAt R p ![a, b, k, x, h] := by
  obtain ⟨r,row,r0,r1⟩ := RimAt.start geo dp turn
  obtain ⟨i,hi⟩ := row.covers ph
  obtain ⟨j,kj⟩ := row.covers pk
  have l := (rim_adj geo row 0 i).mp (by rwa [r0,hi])
  have t := (rim_adj geo row 1 j).mp (by rwa [r1,kj])
  have i4 : i = 4 := by
    rcases l with rfl|e
    · have eq : h = b := hi.symm.trans r1
      rw [eq] at dh
      omega
    fin_cases i <;> first | rfl | contradiction
  have j2 : j = 2 := by
    rcases t with rfl|e
    · rfl
    have j0 : j = 0 := by fin_cases j <;> first | rfl | contradiction
    rw [j0,r0] at kj
    rw [← kj] at dk
    omega
  subst i j
  have eq : r = ![a, b, k, r 3, h] := by
    funext l
    fin_cases l <;> first | rfl | assumption
  exact ⟨_,eq ▸ row⟩

theorem high_arc (safe : PairChecks R) (nt : ¬SoleTurn G) (closed : ClosedFree R)
    (dp : G.degree p = 5) (da : station G a = soleFive) (db : station G b = soleFive)
    (dh : G.degree h = 7) (dk : G.degree k = 7)
    (turn : Corner R p b a) (ph : G.Adj p h) (pk : G.Adj p k)
    (ah : G.Adj a h) (bk : G.Adj b k) :
    ∃ x, G.Adj p x ∧ 7 ≤ G.degree x ∧ G.Adj h x ∧ G.Adj k x := by
  obtain ⟨x,row⟩ := facing geo dp (sole_iff.mp da).1 (sole_iff.mp db).1 dh dk turn ph pk ah bk
  have hx : G.Adj h x := (row.edge geo.triangular 3).symm
  have kx : G.Adj k x := row.edge geo.triangular 2
  refine ⟨x,row.spoke 3,?_,hx,kx⟩
  have n : G.degree x ≠ 5 :=
    distant nt dh da ah.symm ph.symm hx (row.spoke 0).symm (row.spoke 3)
      (row.dist.ne (by decide : (0 : Fin 5) ≠ 3))
  have no : G.degree x ≠ 6 :=
    fun d => triangle_disk geo safe closed dp da db dh dk d row
  have := geo.minimum_degree x
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
