import MettapediaFourColor.CylinderSites
import MettapediaFourColor.HexagonalParityTransport

/-!
# Native hexagonal sites transporting parity along a cylinder

Two choices of a rim-rooted fan move one defect between the adjacent
rows. Their readings are taken from the actual cyclic vertex star.
-/
namespace FourColor.CylinderDarts
open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite FanHoleStar
open GoertzelV24RotationSpliceConstructor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (c : Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i) (rim : ∀ i j, c.SameCycle i j)
  (noTwo : ∀ i, c (c i) ≠ i)

def innerSite (r : Band k) (positive : r.val ≠ 0) (i : I) (p : Fin 6) :
    Site (system k c root noFixed) where
  hexagon := true
  dart := innerStar k c r positive i p
  arity := by
    have src := (inner_source_iff k c r positive i (innerStar k c r positive i p)).mpr ⟨p,rfl⟩
    change degree (system k c root noFixed) (source k c _) = 6
    rw [src]
    exact degree_inner k c root noFixed r positive i
  boundary := by
    intro a b equal
    have src := (inner_source_iff k c r positive i (innerStar k c r positive i p)).mpr ⟨p,rfl⟩
    apply spoke_injective (system k c root noFixed) _ (geometry k c root noFixed rim)
      (by change degree (system k c root noFixed) (source k c _) = 6
          rw [src]; exact degree_inner k c root noFixed r positive i) (Or.inr rfl)
    apply source_pair_injective k c noFixed noTwo
    exact Prod.ext
      ((spoke_source (system k c root noFixed) (innerStar k c r positive i p) a).trans
        (spoke_source (system k c root noFixed) (innerStar k c r positive i p) b).symm) equal

theorem innerSite_hub (r : Band k) (positive : r.val ≠ 0) (i : I) (p : Fin 6) :
    (innerSite k c root noFixed rim noTwo r positive i p).hub = .inl (lower r,i) :=
  (inner_source_iff k c r positive i _).mpr ⟨p,rfl⟩

theorem innerSite_forward (r : Band k) (positive : r.val ≠ 0) (i : I) (v : Vertex k I) :
    (innerSite k c root noFixed rim noTwo r positive i 5).contribution v =
      (if Sum.inl (lower (previous r positive),c i) = v then 1 else 0) +
      (if Sum.inl (upper r,i) = v then 1 else 0) := by
  simp [Site.contribution,innerSite,innerStar,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,system,raw,RewiredDartSystem.toRotationSystem,
    rho,phi,alpha,face,flip,source,pow_succ,Perm.mul_apply,positive,
    previous_not_last,next_previous,upper_previous,lower_next,Nat.add_comm]

theorem innerSite_backward (r : Band k) (positive : r.val ≠ 0) (i : I) (v : Vertex k I) :
    (innerSite k c root noFixed rim noTwo r positive i 2).contribution v =
      (if Sum.inl (lower (previous r positive),i) = v then 1 else 0) +
      (if Sum.inl (upper r,c.symm i) = v then 1 else 0) := by
  simp [Site.contribution,innerSite,innerStar,parityContribution,neighbour,reverse,
    spoke,FanHoleStencil.size,system,raw,RewiredDartSystem.toRotationSystem,
    rho,phi,alpha,face,flip,source,pow_succ,Perm.mul_apply,positive,
    previous_not_last,next_previous,upper_previous,lower_next,Nat.add_comm]

/-- Any edge between two rows is either a cyclic rim edge or one of the
actual vertical/slant edges of an adjacent band. -/
theorem row_adjacent_cases (r s : Row k) (i j : I)
    (edge : (rotationPrimalGraph (system k c root noFixed)).Adj (.inl (r,i)) (.inl (s,j))) :
    (r = s ∧ (j = c i ∨ i = c j)) ∨
    (r.val+1 = s.val ∧ (j = i ∨ i = c j)) ∨
    (s.val+1 = r.val ∧ (j = i ∨ j = c i)) := by
  obtain ⟨d,src,dst⟩ := edge
  change source k c d = .inl (r,i) at src
  change source k c (flip k c d) = .inl (s,j) at dst
  rw [reverse_source_target] at dst
  rcases d with ⟨⟨kind,p⟩,a⟩
  rcases kind with cap | ⟨side,t⟩
  · cases cap <;> fin_cases p <;> simp [source] at src
    all_goals simp [source,face] at dst
    all_goals obtain ⟨rfl,rfl⟩ := src
    all_goals obtain ⟨rfl,rfl⟩ := dst
    all_goals simp
  · cases side <;> fin_cases p <;> simp [source] at src
    all_goals simp [source,face] at dst
    all_goals obtain ⟨rfl,rfl⟩ := src
    all_goals obtain ⟨rfl,rfl⟩ := dst
    all_goals simp [lower,upper]

end
end FourColor.CylinderDarts
