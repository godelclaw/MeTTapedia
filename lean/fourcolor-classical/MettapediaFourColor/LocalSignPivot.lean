import MettapediaFourColor.LocalSignParity

/-!
# Moving a pair by one joint ternary update
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

variable {x y : V → Trit}

omit [DecidableEq V] in
include g in
theorem second (h : A.image x) (hi : x i = 0) : ∃ j, j ≠ i ∧ x j = 0 := by
  classical
  obtain ⟨f,u,rfl⟩ := h
  have d : amount G (stain f) i ≠ 0 := by
    rw [reading g A u,ite_eq_left hi]
    exact bright _
  obtain ⟨j,n,t,_⟩ := Dual.second_source g d
  refine ⟨j,n,?_⟩
  by_contra later
  exact t (by rw [reading g A u,ite_eq_right later])

def Pivot (x y : V → Trit) := ∀ v, x v ≠ 0 → y v = 0 ∨ y v = x v

omit [Fintype V] [DecidableEq V] in
theorem kept (p : Pivot x y) (i : V) :
    (x + y) i = 0 ↔ x i = 0 ∧ y i = 0 := by
  have tr : ∀ a b : Trit, (a ≠ 0 → b = 0 ∨ b = a) →
      (a + b = 0 ↔ a = 0 ∧ b = 0) := by decide +kernel
  exact tr _ _ (p i)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem add (h : A.image x) (k : A.image y) : A.image (x + y) := by
  convert combine h k 1 1 using 1
  funext i
  simp

omit [DecidableEq V] in
include g in
theorem pivot_options (h : A.image x) (k : A.image y)
    (tips : only x i j) (p : Pivot x y) :
    (only (x + y) i j ∧ y i = 0 ∧ y j = 0) ∨ ∀ v, (x + y) v ≠ 0 := by
  by_cases full : ∀ v, (x + y) v ≠ 0
  · exact .inr full
  push Not at full
  obtain ⟨u,hu⟩ := full
  obtain ⟨v,n,hv⟩ := second g (add h k) hu
  obtain ⟨ui,uy⟩ := (kept p u).mp hu
  obtain ⟨vi,vy⟩ := (kept p v).mp hv
  have a := (tips u).mp ui
  have b := (tips v).mp vi
  have heads : y i = 0 ∧ y j = 0 := by grind
  refine .inl ⟨fun l => ?_,heads⟩
  rw [kept p,tips]
  grind

omit [DecidableEq V] in
include g in
theorem finish_at_either (h : A.image x) (k : A.image y)
    (tips : only x i j) (p : Pivot x y) (hit : y i ≠ 0 ∨ y j ≠ 0) :
    (∀ v, (x + y) v ≠ 0) ∧ TaitColorable G := by
  rcases pivot_options g h k tips p with ⟨_,u,v⟩|t
  · exact (hit.elim (· u) (· v)).elim
  exact ⟨t,recover g (add h k) t⟩

omit [DecidableEq V] in
include g in
theorem complete_zero (p : Coherent A) (h : A.image x) (full : ∀ i, x i ≠ 0) :
    phase G x = 0 := by
  apply phase_zero g p h (M := fun _ => false)
  exact ⟨fun _ _ _ a => (Bool.false_ne_true a).elim,
    fun v _ _ _ _ _ _ _ _ _ a => (full v a).elim⟩

omit [DecidableEq V] in
include g in
theorem opened_zero (p : Coherent A) (h : A.image x) (e : G.Adj i j)
    (tips : only x i j) : phase G x = 0 := by
  classical
  obtain ⟨f,u,rfl⟩ := h
  rw [← p _ (punched g u tips e).sum]
  exact sum_congr rfl fun d _ => (turn_hole tips d.fst).symm

end
end FourColor.Augment.Local.Sign
