import MettapediaFourColor.SingleSixAdjacentFanSupply
import MettapediaFourColor.RotationStarBypass
import MettapediaFourColor.ConnectedRegionBoundary

/-!
# The supplied adjacent-tip fan has a connected complement

Every selected hat sees one removed petal at an end, or two facially
consecutive removed petals in the middle. Actual surviving star paths
join all free vertices to the adjacent retained tips. Ambient paths then
join every remaining exterior vertex to that same component.
-/
namespace FourColor.SingleSixAdjacentFanConnected

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation PairedFanReconstruction
open SingleSixRimStars (A boundary)
open SingleSixEvenWheelGeometry (rimSlot)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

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
local notation "H" => SingleSixEvenWheelGeometry.hat rotation d (m := m) cyclic arity tri
local notation "O" => SingleSixAdjacentFanSupply.occurrence rotation d cyclic arity tri
  five six sphere minimum degrees
local notation "K" => AdjacentTipFanOccurrence.Data.cluster
  (SingleSixAdjacentFanSupply.occurrence rotation d cyclic arity tri
    five six sphere minimum degrees)
local notation "Live" => ↥(Kᶜ)

def freeVertex (i : Fin (m + 2)) : Live := ⟨(O).free i,(O).free_outside i⟩
def root : Live := ⟨(O).start,(O).start_outside⟩

private theorem rim_inside (i : Fin (2 * m + 6)) (large : 2 ≤ i.val) : R i ∈ K := by
  obtain ⟨p,index⟩ := SingleSixEvenWheelGeometry.rimSlot_covers m i large
  have member := (O).petal_inside p
  change R (rimSlot p) ∈ K at member
  rwa [index] at member

private theorem hat_removed (i : Fin (m + 3)) (v : V)
    (edge : G.Adj (H i) v) (inside : v ∈ K) :
    v = R ⟨2 * i.val + 1,by omega⟩ ∨ v = R ((⟨2 * i.val + 1,by omega⟩ : Fin (2 * m + 6)) + 1) := by
  by_cases active : ∃ p, v = (O).petal p
  · obtain ⟨p,rfl⟩ := active
    have indices := (SingleSixOuterCircuit.ordinary_incidence rotation d cyclic arity tri
      five six sphere minimum degrees ⟨2 * i.val + 1,by omega⟩ (rimSlot p)).mp edge
    rcases indices with first | second
    · exact Or.inl (congrArg R first)
    · exact Or.inr (congrArg R second)
  · have away : ∀ p, v ≠ (O).petal p := by simpa only [not_exists] using active
    exact ((O).rigid_independent ((O).hat_inside ⟨i,rfl⟩) inside
      ((O).hat_ne_petal _ ⟨i,rfl⟩) away edge).elim

private theorem hat_paths (i : Fin (m + 3)) (u v : Live)
    (first : G.Adj (H i) u.val) (second : G.Adj (H i) v.val) :
    (G.induce Kᶜ).Reachable u v := by
  let j : Fin (2 * m + 6) := ⟨2 * i.val + 1,by omega⟩
  have corner := SingleSixRimStars.middle rotation d cyclic arity tri five six j
  by_cases start : i.val = 0
  · let base : G.Dart := ⟨(H i,R (j + 1)),corner.1⟩
    apply RotationStarBypass.one rotation tri cyclic K base _ u v first second
    intro w edge
    constructor
    · intro member
      rcases hat_removed rotation d cyclic arity tri five six sphere minimum degrees
          i w edge member with bad | good
      · have index : j = 1 := Fin.ext (by dsimp only [j]; simp only [Fin.val_one]; omega)
        change w = R j at bad
        rw [index] at bad
        exact ((O).start_outside (show R 1 ∈ K from bad ▸ member)).elim
      · exact good
    · intro same
      rw [same]
      apply rim_inside rotation d cyclic arity tri five six sphere minimum degrees
      have value : (j + 1).val = 2 := by
        rw [Fin.val_add,Fin.val_one]
        dsimp only [j]
        rw [show 2 * i.val + 1+1 = 2 by omega,Nat.mod_eq_of_lt (by omega)]
      omega
  · by_cases finish : i.val = m + 2
    · let base : G.Dart := ⟨(H i,R j),corner.2.1⟩
      apply RotationStarBypass.one rotation tri cyclic K base _ u v first second
      intro w edge
      constructor
      · intro member
        rcases hat_removed rotation d cyclic arity tri five six sphere minimum degrees
            i w edge member with good | bad
        · exact good
        · have index : j + 1 = 0 := by
            apply Fin.ext
            rw [Fin.val_add,Fin.val_one]
            dsimp only [j]
            rw [show 2 * i.val + 1+1 = 2 * m + 6 by omega,Nat.mod_self]
            rfl
          change w = R (j + 1) at bad
          rw [index] at bad
          exact ((O).finish_outside (show R 0 ∈ K from bad ▸ member)).elim
      · intro same
        rw [same]
        apply rim_inside rotation d cyclic arity tri five six sphere minimum degrees
        change 2 ≤ 2 * i.val + 1
        omega
    · let base : G.Dart := ⟨(H i,R j),corner.2.1⟩
      apply RotationStarBypass.two rotation tri cyclic K base (R (j + 1)) corner _ u v first second
      intro w edge
      constructor
      · exact hat_removed rotation d cyclic arity tri five six sphere minimum degrees i w edge
      · rintro (same | same)
        · rw [same]
          apply rim_inside rotation d cyclic arity tri five six sphere minimum degrees
          change 2 ≤ 2 * i.val + 1
          omega
        · rw [same]
          apply rim_inside rotation d cyclic arity tri five six sphere minimum degrees
          have bounded : 2 * i.val + 1+1 < 2 * m + 6 := by have := i.isLt; omega
          rw [Fin.val_add,Fin.val_one]
          dsimp only [j]
          rw [Nat.mod_eq_of_lt bounded]
          omega

omit [DecidableEq V] in
include five six in
private theorem boundary_step (i : Fin (2 * m + 6)) (bounded : i.val + 1 < 2 * m + 6) :
    G.Adj (B i) (B ⟨i.val + 1,bounded⟩) := by
  have notLast : i ≠ -1 := by
    intro equal
    have value := congrArg Fin.val equal
    simp only [Fin.coe_neg_one] at value
    omega
  have edge := SingleSixOuterCircuit.ordinary_edge rotation d cyclic arity tri five six i notLast
  have index : i + 1 = (⟨i.val + 1,bounded⟩ : Fin (2 * m + 6)) := by
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt bounded]
  rwa [index] at edge

private theorem free_left (i : Fin (m + 2)) : G.Adj (H i.castSucc) ((O).free i) := by
  let k : Fin (2 * m + 6) := ⟨2 * i.val + 1,by have := i.isLt; omega⟩
  have bounded : k.val + 1 < 2 * m + 6 := by
    change 2 * i.val + 1 + 1 < 2 * m + 6
    have := i.isLt
    omega
  have edge := boundary_step rotation d cyclic arity tri five six k bounded
  exact edge

private theorem free_right (i : Fin (m + 2)) : G.Adj (H i.succ) ((O).free i) := by
  let k : Fin (2 * m + 6) := ⟨2 * i.val + 2,by have := i.isLt; omega⟩
  have bounded : k.val + 1 < 2 * m + 6 := by
    change 2 * i.val + 2 + 1 < 2 * m + 6
    have := i.isLt
    omega
  have edge := boundary_step rotation d cyclic arity tri five six k bounded
  have index : (⟨k.val + 1,bounded⟩ : Fin (2 * m + 6)) =
      ⟨2 * i.succ.val + 1,by have := i.isLt; simp only [Fin.val_succ]; omega⟩ := by
    apply Fin.ext
    dsimp only [k]
    simp only [Fin.val_succ]
    omega
  change G.Adj (B k) (B ⟨k.val + 1,bounded⟩) at edge
  rw [index] at edge
  exact edge.symm

private theorem free_reaches (i : Fin (m + 2)) : (G.induce Kᶜ).Reachable
    (freeVertex rotation d cyclic arity tri five six sphere minimum degrees i)
    (root rotation d cyclic arity tri five six sphere minimum degrees) := by
  have all : ∀ k (bound : k < m + 2), (G.induce Kᶜ).Reachable
      (freeVertex rotation d cyclic arity tri five six sphere minimum degrees ⟨k,bound⟩)
      (root rotation d cyclic arity tri five six sphere minimum degrees) := by
    intro k
    induction k with
    | zero =>
      intro bound
      apply hat_paths rotation d cyclic arity tri five six sphere minimum degrees 0
      · exact free_left rotation d cyclic arity tri five six sphere minimum degrees ⟨0,bound⟩
      · exact (SingleSixRimStars.middle rotation d cyclic arity tri five six
          (1 : Fin (2 * m + 6))).2.1
    | succ k ih =>
      intro bound
      let a : Fin (m + 2) := ⟨k,by omega⟩
      let b : Fin (m + 2) := ⟨k + 1,bound⟩
      have first := free_left rotation d cyclic arity tri five six sphere minimum degrees b
      have second := free_right rotation d cyclic arity tri five six sphere minimum degrees a
      have index : a.succ = b.castSucc := Fin.ext rfl
      rw [index] at second
      exact (hat_paths rotation d cyclic arity tri five six sphere minimum degrees
        b.castSucc _ _ first second).trans (ih (by omega))
  exact all i.val i.isLt

theorem connected : (G.induce Kᶜ).Connected := by
  let root := root rotation d cyclic arity tri five six sphere minimum degrees
  have tip (v : Live) (which : v.val = (O).start ∨ v.val = (O).finish) :
      (G.induce Kᶜ).Reachable v root := by
    rcases which with start | finish
    · have same : v = root := Subtype.ext start
      rw [same]
    · have step : (G.induce Kᶜ).Adj v root := by
        change G.Adj v.val (O).start
        rw [finish]
        exact (O).tips_adjacent.symm
      exact step.reachable
  apply ConnectedRegionBoundary.connected G Kᶜ root sphere.connected
  intro u removed v edge
  have inside : u ∈ K := by simpa only [Set.mem_compl_iff,not_not] using removed
  rcases inside with hub | ⟨p,petal⟩ | hat
  · rw [hub] at edge
    rcases ((O).hub_adj v.val).mp edge with start | finish | ⟨p,same⟩
    · exact tip v (Or.inl start)
    · exact tip v (Or.inr finish)
    · exact (v.property (same ▸ (O).petal_inside p)).elim
  · rw [petal] at edge
    have away : v.val ≠ (O).hub := fun same => v.property (same ▸ (O).hub_inside)
    have outside : ∀ q, v.val ≠ (O).petal q := fun q same =>
      v.property (same ▸ (O).petal_inside q)
    rcases (O).attachments p v.val edge away outside with hat | free | start | finish
    · exact (v.property ((O).hat_inside hat)).elim
    · have same : v = freeVertex rotation d cyclic arity tri five six sphere minimum degrees p.1 :=
        Subtype.ext free
      rw [same]
      exact free_reaches rotation d cyclic arity tri five six sphere minimum degrees p.1
    · exact tip v (Or.inl start.2.2)
    · exact tip v (Or.inr finish.2.2)
  · obtain ⟨i,same⟩ := hat
    rw [← same] at edge
    by_cases first : i.val = 0
    · have index : i = 0 := Fin.ext first
      subst i
      have atTip := (SingleSixRimStars.middle rotation d cyclic arity tri five six
        (1 : Fin (2 * m + 6))).2.1
      exact hat_paths rotation d cyclic arity tri five six sphere minimum degrees
        0 v root edge atTip
    · let j : Fin (m + 2) := ⟨i.val - 1,by have := i.isLt; omega⟩
      have index : j.succ = i := Fin.ext (by dsimp only [j]; simp only [Fin.val_succ]; omega)
      have next := free_right rotation d cyclic arity tri five six sphere minimum degrees j
      rw [index] at next
      exact (hat_paths rotation d cyclic arity tri five six sphere minimum degrees
        i v _ edge next).trans
          (free_reaches rotation d cyclic arity tri five six sphere minimum degrees j)

end
end FourColor.SingleSixAdjacentFanConnected
