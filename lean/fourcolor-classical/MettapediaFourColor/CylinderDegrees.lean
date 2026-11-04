import MettapediaFourColor.CylinderSphere
import MettapediaFourColor.SimpleSphericalBacking

/-!
# Exact degrees of the capped cylinder

Every cap-adjacent row has degree five and every other row degree six.
The poles have the column count as their degree.
-/

namespace FourColor.CylinderDarts
open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24RotationSystemPrimalGraphBacking
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (c : Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

theorem degree_of_star {n : ℕ} (v : Vertex k I) (star : Fin n → Dart k I)
    (inj : Function.Injective star)
    (all : ∀ d, source k c d = v ↔ ∃ p, star p = d) :
    EulerianSphere.degree (system k c root noFixed) v = n := by
  have darts : (system k c root noFixed).dartsAt v = Finset.univ.map ⟨star,inj⟩ := by
    ext d
    change (d ∈ Finset.univ.filter (fun d => source k c d = v)) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    change source k c d = v ↔ ∃ p, star p = d
    exact all d
  rw [EulerianSphere.degree,darts,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem degree_top (i : I) : EulerianSphere.degree (system k c root noFixed) (.inl (0,i)) = 5 :=
  degree_of_star k c root noFixed _ _ (topStar_injective k c i) (top_source_iff k c i)

theorem degree_bottom (i : I) :
    EulerianSphere.degree (system k c root noFixed) (.inl (Fin.last (k+1),i)) = 5 :=
  degree_of_star k c root noFixed _ _ (bottomStar_injective k c i) (bottom_source_iff k c i)

theorem degree_inner (r : Band k) (positive : r.val ≠ 0) (i : I) :
    EulerianSphere.degree (system k c root noFixed) (.inl (lower r,i)) = 6 :=
  degree_of_star k c root noFixed _ _ (innerStar_injective k c r positive i)
    (inner_source_iff k c r positive i)

def poleEmbedding (pole : Bool) : I ↪ Dart k I where
  toFun i := ((.inl pole,0),i)
  inj' := fun _ _ eq => congrArg Prod.snd eq

theorem pole_darts (pole : Bool) :
    (system k c root noFixed).dartsAt (.inr pole) = Finset.univ.map (poleEmbedding k pole) := by
  change (Finset.univ.filter fun d : Dart k I => source k c d = .inr pole) = _
  ext d
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with cap | ⟨side,r⟩
  · cases pole <;> cases cap <;> fin_cases p <;> simp [source,poleEmbedding]
  · cases side <;> fin_cases p <;> simp [source,poleEmbedding]

theorem degree_pole (pole : Bool) :
    EulerianSphere.degree (system k c root noFixed) (.inr pole) = Fintype.card I := by
  rw [EulerianSphere.degree,pole_darts,Finset.card_map,Finset.card_univ]

theorem row_degree (r : Row k) (i : I) :
    EulerianSphere.degree (system k c root noFixed) (.inl (r,i)) =
      if r = 0 ∨ r = Fin.last (k+1) then 5 else 6 := by
  by_cases zero : r = 0
  · subst r
    simp [degree_top]
  · by_cases last : r = Fin.last (k+1)
    · subst r
      simp [degree_bottom]
    · have bound := r.isLt
      have lastval : r.val ≠ k+1 := fun h => last (Fin.ext h)
      let s : Band k := ⟨r.val,by omega⟩
      have pos : s.val ≠ 0 := fun h => zero (Fin.ext h)
      have equal : lower s = r := Fin.ext rfl
      rw [if_neg (not_or.mpr ⟨zero,last⟩),← equal]
      exact degree_inner k c root noFixed s pos i

theorem minimum_five (width : 5 ≤ Fintype.card I) (v : Vertex k I) :
    5 ≤ EulerianSphere.degree (system k c root noFixed) v := by
  rcases v with ⟨r,i⟩ | pole
  · rw [row_degree]
    split_ifs <;> decide
  · simpa only [degree_pole] using width

end
end FourColor.CylinderDarts
