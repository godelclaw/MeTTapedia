import MettapediaFourColor.CylinderFaceDarts
import MettapediaFourColor.BipyramidSphere

/-!
# Ordered vertex stars in a capped cylinder

The end rings have five incident darts and the inner rings have six.
The listed darts are the actual cyclic order, including the neighbouring
band on either side of an interior row.
-/

namespace FourColor.CylinderDarts
open Equiv Equiv.Perm
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) (c : Perm I)

def topStar (i : I) : Fin 5 → Dart k I
  | 0 => ((.inl false,2),c.symm i)
  | 1 => ((.inl false,1),i)
  | 2 => ((.inr (false,0),1),i)
  | 3 => ((.inr (true,0),0),c.symm i)
  | 4 => ((.inr (false,0),0),c.symm i)

def bottomStar (i : I) : Fin 5 → Dart k I
  | 0 => ((.inl true,2),i)
  | 1 => ((.inl true,1),c.symm i)
  | 2 => ((.inr (true,Fin.last k),2),c.symm i)
  | 3 => ((.inr (false,Fin.last k),2),i)
  | 4 => ((.inr (true,Fin.last k),1),i)

def innerStar (r : Band k) (positive : r.val ≠ 0) (i : I) : Fin 6 → Dart k I
  | 0 => ((.inr (false,r),1),i)
  | 1 => ((.inr (true,r),0),c.symm i)
  | 2 => ((.inr (false,r),0),c.symm i)
  | 3 => ((.inr (true,previous r positive),2),c.symm i)
  | 4 => ((.inr (false,previous r positive),2),i)
  | 5 => ((.inr (true,previous r positive),1),i)

theorem topStar_step (i : I) (p : Fin 5) :
    rho k c (topStar k c i p) = topStar k c i (p+1) := by
  fin_cases p <;> simp [rho,phi,alpha,face,flip,topStar]

theorem bottomStar_step (i : I) (p : Fin 5) :
    rho k c (bottomStar k c i p) = bottomStar k c i (p+1) := by
  fin_cases p <;> simp [rho,phi,alpha,face,flip,bottomStar]

theorem innerStar_step (r : Band k) (positive : r.val ≠ 0) (i : I) (p : Fin 6) :
    rho k c (innerStar k c r positive i p) = innerStar k c r positive i (p+1) := by
  fin_cases p <;> simp [rho,phi,alpha,face,flip,innerStar,positive,
    previous_not_last,next_previous]

theorem topStar_injective (i : I) : Function.Injective (topStar k c i) := by
  intro p q equal
  fin_cases p <;> fin_cases q <;> simp_all [topStar]

theorem bottomStar_injective (i : I) : Function.Injective (bottomStar k c i) := by
  intro p q equal
  fin_cases p <;> fin_cases q <;> simp_all [bottomStar]

theorem innerStar_injective (r : Band k) (positive : r.val ≠ 0) (i : I) :
    Function.Injective (innerStar k c r positive i) := by
  intro p q equal
  fin_cases p <;> fin_cases q <;> simp_all [innerStar]

theorem top_source_iff (i : I) (d : Dart k I) :
    source k c d = .inl (0,i) ↔ ∃ p, topStar k c i p = d := by
  rcases d with ⟨⟨kind,p⟩,j⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;>
      simp [-Fin.val_eq_zero_iff,source,topStar,Fin.exists_fin_succ,Prod.mk.injEq,Fin.ext_iff,
        Equiv.symm_apply_eq,Equiv.eq_symm_apply] <;> aesop <;> apply Fin.ext <;> simp_all
  · cases side <;> fin_cases p <;>
      simp [-Fin.val_eq_zero_iff,source,topStar,Fin.exists_fin_succ,Prod.mk.injEq,Fin.ext_iff,
        lower,upper,Equiv.symm_apply_eq,Equiv.eq_symm_apply] <;> aesop <;> apply Fin.ext <;> simp_all [Nat.mod_eq_of_lt r.isLt]

theorem bottom_source_iff (i : I) (d : Dart k I) :
    source k c d = .inl (Fin.last (k+1),i) ↔ ∃ p, bottomStar k c i p = d := by
  rcases d with ⟨⟨kind,p⟩,j⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;>
      simp [-Fin.val_eq_zero_iff,source,bottomStar,Fin.exists_fin_succ,Prod.mk.injEq,Fin.ext_iff,
        Equiv.symm_apply_eq,Equiv.eq_symm_apply] <;> aesop <;> apply Fin.ext <;> simp_all
  · have bound := r.isLt
    cases side <;> fin_cases p <;>
      simp [-Fin.val_eq_zero_iff,source,bottomStar,Fin.exists_fin_succ,Prod.mk.injEq,Fin.ext_iff,
        lower,upper,Equiv.symm_apply_eq,Equiv.eq_symm_apply] <;> try omega
    all_goals constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a.symm,b.symm⟩

theorem inner_source_iff (r : Band k) (positive : r.val ≠ 0) (i : I) (d : Dart k I) :
    source k c d = .inl (lower r,i) ↔ ∃ p, innerStar k c r positive i p = d := by
  rcases d with ⟨⟨kind,p⟩,j⟩
  rcases kind with cap | ⟨side,s⟩
  · have bound := r.isLt
    cases cap <;> fin_cases p <;>
      simp [-Fin.val_eq_zero_iff,source,innerStar,Fin.exists_fin_succ,Prod.mk.injEq,Fin.ext_iff,
        lower,upper,previous,Equiv.symm_apply_eq,Equiv.eq_symm_apply] <;> try omega
  · have bound := r.isLt
    have sbound := s.isLt
    cases side <;> fin_cases p <;>
      simp [-Fin.val_eq_zero_iff,source,innerStar,Fin.exists_fin_succ,Prod.mk.injEq,Fin.ext_iff,
        lower,upper,previous,Equiv.symm_apply_eq,Equiv.eq_symm_apply] <;> try omega
    all_goals constructor <;> rintro ⟨a,b⟩ <;> exact ⟨by omega,b.symm⟩

end
end FourColor.CylinderDarts
