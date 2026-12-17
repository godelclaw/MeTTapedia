import MettapediaFourColor.LayerRecognition
import MettapediaFourColor.LayerWidthFive

/-! # A periodic source on an odd cylinder

Reverse membership in the source set at column zero. A row is then
a path and an exceptional vertex. The path's phase changes after two
rows. This law works at all odd widths, including the very cylinders
that force a growing number of sources.
-/
namespace FourColor.Layer.Cylinder
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
open CylinderDarts HingeCylinder
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {k n : ℕ}

def low (r i : ℕ) := (r + if i = 0 then 1 else 0) % 2

def tone (r i : ℕ) := if i = 0 then (r + 1) / 2 + 1 else r / 2 + i

def periodic : V k n → ℕ
  | .inl (r,i) => low r.val i.val
  | .inr false => 1
  | .inr true => (k + 2) % 2

def phase : V k n → ℕ
  | .inl (r,i) => tone r.val i.val
  | .inr false => 0
  | .inr true => (k + 2) / 2

theorem near (v : V k n) : periodic v ≤ 1 := by
  rcases v with ⟨r,i⟩|b
  · simp only [periodic,low]
    omega
  · cases b <;> simp only [periodic] <;> omega

theorem distances : Levels (graph k n) periodic := by
  constructor
  · exact fun u _ _ => le_trans (near u) (Nat.succ_pos _)
  rintro (⟨r,i⟩|b) nz
  · cases r using Fin.cases with
    | zero =>
      have eq : i = 0 := by
        by_contra e
        have v : i.val ≠ 0 := fun h => e (Fin.ext h)
        exact nz (by simp [periodic,low,v])
      subst i
      exact ⟨.inl (0,1),edge ((.inl false,1),0),rfl⟩
    | succ r =>
      refine ⟨.inl (lower r,i),(edge (k := k) (n := n) ((.inr (false,r),1),i)).symm,?_⟩
      simp only [periodic,low,lower,Fin.val_succ,Fin.val_castSucc] at nz ⊢
      omega
  · cases b
    · exact ⟨.inl (0,1),edge ((.inl false,0),1),rfl⟩
    · refine ⟨.inl (Fin.last (k+1),1),
        (edge (k := k) (n := n) ((.inl true,2),1)).symm,?_⟩
      simp only [periodic,low,Fin.val_last] at nz ⊢
      rw [ite_eq_right (show (1 : Fin (n + 5)).val ≠ 0 by simp)]
      omega

private def OK (u v : V k n) :=
  periodic u = periodic v → phase u % 2 ≠ phase v % 2

private theorem OK.symm {u v : V k n} (a : OK u v) : OK v u :=
  fun eq => (a eq.symm).symm

private theorem next_col (i : Fin (n + 5)) :
    ((rot n i).val = i.val + 1) ∨ (i.val = n + 4 ∧ (rot n i).val = 0) := by
  rw [rot,FiniteAntiprism.cycle,finRotate_apply,Fin.val_add,
    show (1 : Fin (n + 5)).val = 1 by simp]
  by_cases e : i.val + 1 = n + 5
  · exact .inr ⟨by omega,by rw [e,Nat.mod_self]⟩
  · exact .inl (Nat.mod_eq_of_lt (by omega))

private theorem seams (odd : (n + 5) % 2 = 1) (d : D k n) :
    OK (source k (rot n) d) (source k (rot n) (face k d)) := by
  have cap (r : Row k) (i : Fin (n + 5)) :
      low r.val i.val = (r.val + 1) % 2 →
        tone r.val i.val % 2 ≠ (r.val + 1) / 2 % 2 := by
    unfold low tone
    split_ifs <;> omega
  have north (i : Fin (n + 5)) : OK (.inl (0,i) : V k n) (.inr false) := by
    change low 0 i.val = 1 → tone 0 i.val % 2 ≠ 0
    by_cases zero : i.val = 0
    · rw [zero]; decide +kernel
    · simp [low,zero]
  have south (i : Fin (n + 5)) : OK (.inl (Fin.last (k+1),i) : V k n) (.inr true) :=
    cap (Fin.last (k+1)) i
  have rim (r : Row k) (i : Fin (n + 5)) : OK (.inl (r,i) : V k n) (.inl (r,rot n i)) := by
    simp only [OK,periodic,phase,low,tone]
    rcases next_col i with a|a <;> split_ifs <;> omega
  have upright (r : Band k) (i : Fin (n + 5)) :
      OK (.inl (lower r,i) : V k n) (.inl (upper r,i)) := by
    simp only [OK,periodic,low,lower,upper,Fin.val_succ,Fin.val_castSucc]
    omega
  have slant (r : Band k) (i : Fin (n + 5)) :
      OK (.inl (lower r,rot n i) : V k n) (.inl (upper r,i)) := by
    simp only [OK,periodic,phase,low,tone,lower,upper,Fin.val_succ,Fin.val_castSucc]
    rcases next_col i with a|a <;> split_ifs <;> omega
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with pole|⟨side,r⟩
  · cases pole <;> fin_cases p
    · exact (north i).symm
    · exact rim 0 i
    · exact north _
    · exact (south (rot n i)).symm
    · exact (rim (Fin.last (k+1)) i).symm
    · exact south i
  · cases side <;> fin_cases p
    · exact (rim (lower r) i).symm
    · exact upright r i
    · exact (slant r i).symm
    · exact slant r i
    · exact rim (upper r) i
    · exact (upright r (rot n i)).symm

theorem odd_family (odd : (n + 5) % 2 = 1) :
    Admissible (graph k n) periodic := by
  have geo := geometry k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.cyclic n)
  have simpleEdges := simple k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.no_two n)
  refine (test _ (SimpleSphericalBacking.sphere _ geo simpleEdges)).mpr
    ⟨distances,bit phase,?_⟩
  intro u v a
  have same := (distances.within a.1).mp a.2
  obtain ⟨d,rfl,rfl⟩ := a.1
  unfold bit
  rw [Ne,ZMod.natCast_eq_natCast_iff]
  have ok : OK (source k (rot n) d) (source k (rot n) (CylinderDarts.flip k (rot n) d)) := by
    rw [reverse_source_target]
    exact seams odd d
  exact ok same

theorem all_widths {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (R : RotationSystem.{0, 0, 0} V E) (g : EulerianSphere.Geometry R)
    (simpleR : Function.Injective R.endpoints)
    (hit : detects R (CylinderHeawood.sphere k n)) :
    ∃ h, Admissible (rotationPrimalGraph R) h ∧
      Nonempty ((rotationPrimalGraph R).Coloring Mettapedia.GraphTheory.FourColor.Color) := by
  by_cases even : (n + 5) % 2 = 0
  · obtain ⟨_,h,_,a,c⟩ := capped R g simpleR k n even hit
    exact ⟨h,a,c⟩
  have geo := geometry k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.cyclic n)
  have simpleEdges := simple k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.no_two n)
  obtain ⟨_,a,c⟩ := recognized R _ g geo simpleR simpleEdges (odd_family (by omega)) hit
  exact ⟨_,a,c⟩

/-- The same spheres exclude *all* short sources and all admissible
midpoint coarsenings, yet have a layer colouring with distances 0 and 1. -/
theorem separation (tall : 15 ≤ k + 2) :
    Admissible (graph k 0) periodic ∧ (∀ v : V k 0, periodic v ≤ 1) ∧
    (∀ h : V k 0 → ℕ, Admissible (graph k 0) h → ¬ ShortSource h) ∧
    ∀ (r : SimpleGraphDartRotation.Data (graph k 0)) (m : V k 0 → Prop),
      ¬ MidpointSubdivision.Pattern r m :=
  ⟨odd_family rfl, near, fun _ a small => obstruction tall small a,fun r _ => no_midpoints r⟩

end
end FourColor.Layer.Cylinder
