import MettapediaFourColor.SingleSixOuterDisk
import MettapediaFourColor.QuotientDartGeometry
import MettapediaFourColor.SingleClusterQuotient
import MettapediaFourColor.AdjacentTipFanOccurrence

/-!
# Adjacent retained tips supply an even open fan

At every even hub width at least six, retain the exceptional six-valent
neighbour and the next five-valent neighbour. The remaining neighbours
form one even path. Alternate actual outer vertices are independent;
the retained tips have an actual edge, which forces distinct colours in
any complete exterior colouring. The chosen cluster is connected and
its literal retained-dart quotient is strictly smaller.
-/
namespace FourColor.SingleSixEvenWheelGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open PairedFanReconstruction
open ExceptionalOverlap ExceptionalCoreOrientation
open SingleSixRimStars (A boundary)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

def outerIndex (m : ℕ) (i : Fin (m + 3)) : Fin (2 * m + 7) := ⟨2 * i.val + 2,by omega⟩

private theorem nonconsecutive (m : ℕ) (i j : Fin (m + 3)) :
    outerIndex m i ≠ outerIndex m j + 1 := by
  intro same
  have value := congrArg Fin.val same
  change 2 * i.val + 2 = ((2 * j.val + 2) + 1) % (2 * m + 7) at value
  by_cases bounded : 2 * j.val + 2 + 1 < 2 * m + 7
  · rw [Nat.mod_eq_of_lt bounded] at value
    omega
  · have last : 2 * j.val + 2 + 1 = 2 * m + 7 := by omega
    rw [last,Nat.mod_self] at value
    omega

theorem indices_independent (m : ℕ) (i j : Fin (m + 3)) :
    ¬ (cycleGraph (2 * m + 7)).Adj (outerIndex m i) (outerIndex m j) := by
  intro edge
  rcases cycleGraph_adj.mp edge with first | second
  · exact nonconsecutive m i j (by simpa only [add_comm] using sub_eq_iff_eq_add.mp first)
  · exact nonconsecutive m j i (by simpa only [add_comm] using sub_eq_iff_eq_add.mp second)

def rimSlot {m : ℕ} (p : Fin (m + 2) × Bool) : Fin (2 * m + 6) :=
  ⟨2 * p.1.val + 2 + if p.2 then 1 else 0,by
    have bound := p.1.isLt
    cases p.2 <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega⟩

theorem rimSlot_injective (m : ℕ) :
    Function.Injective (rimSlot (m := m)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ equal
  have value := congrArg Fin.val equal
  cases b <;> cases c
  all_goals simp only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true] at value
  all_goals first
    | omega
    | have index : i = j := Fin.ext (by omega)
      subst j
      rfl

theorem rimSlot_covers (m : ℕ) (i : Fin (2 * m + 6)) (large : 2 ≤ i.val) :
    ∃ p : Petal (m + 2), rimSlot p = i := by
  have bound := i.isLt
  let j : Fin (m + 2) := ⟨(i.val - 2) / 2,by omega⟩
  by_cases odd : (i.val - 2) % 2 = 1
  · refine ⟨(j,true),Fin.ext ?_⟩
    simp only [rimSlot,Fin.val_mk,ite_true,j]
    omega
  · refine ⟨(j,false),Fin.ext ?_⟩
    simp only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false,j]
    omega

private theorem positive_successor {n : ℕ} {a b : Fin (n + 2)}
    (positive : 0 < a.val) (equal : a = b + 1) : a.val = b.val + 1 := by
  have value := congrArg Fin.val equal
  rw [Fin.val_add,Fin.val_one] at value
  by_cases bounded : b.val + 1 < n + 2
  · rwa [Nat.mod_eq_of_lt bounded] at value
  · have bound := b.isLt
    have last : b.val + 1 = n + 2 := by omega
    rw [last,Nat.mod_self] at value
    omega

private theorem positive_cycle_iff {n : ℕ} (a b : Fin (n + 2))
    (first : 0 < a.val) (second : 0 < b.val) :
    (cycleGraph (n + 2)).Adj a b ↔ a.val = b.val + 1 ∨ b.val = a.val + 1 := by
  constructor
  · intro edge
    rcases cycleGraph_adj.mp edge with forward | backward
    · exact Or.inl (positive_successor first
        (by simpa only [add_comm] using sub_eq_iff_eq_add.mp forward))
    · exact Or.inr (positive_successor second
        (by simpa only [add_comm] using sub_eq_iff_eq_add.mp backward))
  · have lift (x y : Fin (n + 2)) (same : x.val = y.val + 1) : x = y + 1 := by
      have bounded : y.val + 1 < n + 2 := same ▸ x.isLt
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt bounded]
      exact same
    rintro (forward | backward)
    · exact cycleGraph_adj.mpr (Or.inl (sub_eq_iff_eq_add.mpr
        (by simpa only [add_comm] using lift a b forward)))
    · exact cycleGraph_adj.mpr (Or.inr (sub_eq_iff_eq_add.mpr
        (by simpa only [add_comm] using lift b a backward)))

theorem rimSlot_row (m : ℕ) (p q : Petal (m + 2)) :
    (cycleGraph (2 * m + 6)).Adj (rimSlot p) (rimSlot q) ↔ row p q := by
  have first : 0 < (rimSlot p).val := by
    rcases p with ⟨i,b⟩
    cases b <;> simp only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have second : 0 < (rimSlot q).val := by
    rcases q with ⟨j,b⟩
    cases b <;> simp only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  rw [positive_cycle_iff (rimSlot p) (rimSlot q) first second]
  rcases p with ⟨i,b⟩
  rcases q with ⟨j,c⟩
  cases b <;> cases c
  all_goals
    simp_all only [rimSlot,Fin.val_mk,Bool.false_eq_true,ite_false,ite_true,row,Fin.ext_iff]
    first
    | omega
    | constructor
      · rintro (forward | backward) <;> omega
      · exact False.elim

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) (cyclic : rotation.IsVertexwiseCyclic)
  (arity : G.degree d.fst = 2 * m + 6) (tri : Triangular rotation)
  (five : ∀ i : Fin (2 * m + 6), i ≠ 0 →
    G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) i) = 5)
  (six : G.degree (PuncturedStarReturns.rim rotation d (n := 2 * m + 1) 0) = 6)
  (sphere : SphericalSixStarSupply.Sphere G rotation) (minimum : ∀ v, 5 ≤ G.degree v)
  (degrees : ∀ v, v ≠ d.fst → G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => A rotation d (n := 2 * m + 1)
local notation "B" => boundary rotation d cyclic arity tri

def hat (i : Fin (m + 3)) : V := B ⟨2 * i.val + 1,by omega⟩
def petal (p : Fin (m + 2) × Bool) : V := R (rimSlot (m := m) p)

def cluster : Set V := {v | v = d.fst ∨ (∃ p, v = petal rotation d (m := m) p) ∨
    ∃ i, v = hat rotation d (m := m) cyclic arity tri i}

include five six sphere minimum degrees in
theorem hats_independent (i j : Fin (m + 3)) :
    ¬ G.Adj (hat rotation d (m := m) cyclic arity tri i)
      (hat rotation d (m := m) cyclic arity tri j) := by
  intro edge
  have observed := (SingleSixOuterDisk.boundary_adj rotation d cyclic arity tri
    five six sphere minimum degrees
    (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 6)).succ
    (⟨2 * j.val + 1,by omega⟩ : Fin (2 * m + 6)).succ).mp edge
  have first : (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 6)).succ = outerIndex m i :=
    Fin.ext rfl
  have second : (⟨2 * j.val + 1,by omega⟩ : Fin (2 * m + 6)).succ = outerIndex m j :=
    Fin.ext rfl
  rw [first,second] at observed
  exact indices_independent m i j observed

omit [DecidableEq V] in
include cyclic arity tri in
theorem tips_adjacent : G.Adj (R 0) (R 1) := by
  have corner := EvenWheelBoundaryReading.hub_corner rotation d cyclic arity (0 : Fin (2*m+6))
  exact (Corner.rotate rotation tri corner).1

omit [DecidableEq V] in
include five in
theorem petals_five (p : Fin (m + 2) × Bool) : G.degree (petal rotation d (m := m) p) = 5 := by
  apply five
  intro same
  have value := congrArg Fin.val same
  have bound := p.1.isLt
  cases p.2 <;> simp only [rimSlot,Fin.val_mk,Fin.val_zero] at value <;> omega

omit [DecidableEq V] in
include five six in
theorem hat_attached (i : Fin (m + 3)) : ∃ p,
    G.Adj (petal rotation d (m := m) p) (hat rotation d (m := m) cyclic arity tri i) := by
  by_cases before : i.val < m + 2
  · let p : Fin (m + 2) × Bool := (⟨i.val,before⟩,false)
    refine ⟨p,?_⟩
    have edge := (SingleSixRimStars.middle rotation d cyclic arity tri five six
      (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 6))).1.symm
    have index : (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 6)) + 1 = rimSlot (m := m) p := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.val_mk,Fin.val_one,rimSlot,p,
        Bool.false_eq_true,ite_false,add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
    change G.Adj (R (rimSlot (m := m) p)) (B ⟨2 * i.val + 1,by omega⟩)
    rw [← index]
    exact edge
  · have last : i.val = m + 2 := by omega
    let p : Fin (m + 2) × Bool := (⟨m + 1,by omega⟩,true)
    refine ⟨p,?_⟩
    have edge := (SingleSixRimStars.middle rotation d cyclic arity tri five six
      (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 6))).2.1.symm
    have index : (⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 6)) = rimSlot (m := m) p := by
      apply Fin.ext
      simp only [Fin.val_mk,rimSlot,p,ite_true]
      omega
    change G.Adj (R (rimSlot (m := m) p)) (B ⟨2 * i.val + 1,by omega⟩)
    rw [← index]
    exact edge

omit [DecidableEq V] in
include five six in
theorem cluster_connected :
    (G.induce (cluster rotation d (m := m) cyclic arity tri)).Connected := by
  let K := cluster rotation d (m := m) cyclic arity tri
  let root : K := ⟨d.fst,Or.inl rfl⟩
  have petal_path (p : Fin (m + 2) × Bool) : (G.induce K).Reachable
      ⟨petal rotation d (m := m) p,Or.inr (Or.inl ⟨p,rfl⟩)⟩ root :=
    (show (G.induce K).Adj
      ⟨petal rotation d (m := m) p,Or.inr (Or.inl ⟨p,rfl⟩)⟩ root from
      (EvenWheelBoundaryReading.petal_adjacent rotation d (rimSlot (m := m) p)).symm).reachable
  have reaches (v : K) : (G.induce K).Reachable v root := by
    rcases v.property with core | ⟨p,same⟩ | ⟨i,same⟩
    · have equal : v = root := Subtype.ext core
      rw [equal]
    · have equal : v = ⟨petal rotation d (m := m) p,Or.inr (Or.inl ⟨p,rfl⟩)⟩ := Subtype.ext same
      rw [equal]
      exact petal_path p
    · obtain ⟨p,edge⟩ := hat_attached rotation d cyclic arity tri five six i
      have step : (G.induce K).Adj v
          ⟨petal rotation d (m := m) p,Or.inr (Or.inl ⟨p,rfl⟩)⟩ := by
        change G.Adj v.val (petal rotation d (m := m) p)
        rw [same]
        exact edge.symm
      exact step.reachable.trans (petal_path p)
  exact {nonempty := ⟨root⟩,preconnected := fun u v => (reaches u).trans (reaches v).symm}

omit [DecidableEq V] in
theorem strict_darts :
    Nat.card {a : G.Dart // QuotientDartGeometry.keep
      (SingleClusterQuotient.quotient (cluster rotation d (m := m) cyclic arity tri)) a} <
        Nat.card G.Dart := by
  let p : Fin (m + 2) × Bool := (0,false)
  let edge : G.Dart := ⟨(d.fst,petal rotation d (m := m) p),
    EvenWheelBoundaryReading.petal_adjacent rotation d (rimSlot (m := m) p)⟩
  apply QuotientDartGeometry.strict_darts _ edge
  have first := SingleClusterQuotient.quotient_inside
    (cluster rotation d (m := m) cyclic arity tri)
    (Or.inl rfl : d.fst ∈ cluster rotation d (m := m) cyclic arity tri)
  have second := SingleClusterQuotient.quotient_inside
    (cluster rotation d (m := m) cyclic arity tri)
    (Or.inr (Or.inl ⟨p,rfl⟩) : petal rotation d (m := m) p ∈
      cluster rotation d (m := m) cyclic arity tri)
  exact first.trans second.symm

end
end FourColor.SingleSixEvenWheelGeometry
