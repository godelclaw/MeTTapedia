import MettapediaFourColor.FiveCylinderSeparation

/-!
# Geometric cancellation on every odd-length five-column cylinder

The top pentagonal hole supplies the two initial defects, the alternating
rows transport them, and one bottom pentagonal hole absorbs the pair.
-/
namespace FourColor.FiveCylinder
open CylinderDarts EulerianSphere FanHoleSite FanHoleBatch
open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem port_first (n : ℕ) (b : Bool) :
    port n 0 b = .inl (0,if b then 1 else 0) := by cases b <;> simp [port,portRow,phase]

theorem port_last (n : ℕ) (b : Bool) :
    port n (Fin.last (n+1)) b =
      .inl (Fin.last (2*n+2),phase (n+1)+if b then 1 else 0) := by
  unfold port
  congr 2

theorem bottom_contribution (n : ℕ) (v : Vertex (2*n+1) Column) :
    (bottom n).contribution v =
      (if Sum.inl (Fin.last (2*n+2),phase (n+1)+2) = v then 1 else 0) +
      (if Sum.inl (Fin.last (2*n+2),phase (n+1)+4) = v then 1 else 0) +
      (if Sum.inr true = v then 1 else 0) := by
  rw [bottom,bottomSite_contribution,cycle_previous,cycle_apply]
  have left : phase (n+1)+3-1 = phase (n+1)+2 := by abel
  have right : phase (n+1)+3+1 = phase (n+1)+4 := by abel
  rw [left,right]

theorem bottom_arithmetic (p i : Column) (kept : i ≠ p+3) :
    (5 + (if p+2 = i then 1 else 0) + (if p+4 = i then 1 else 0) +
      (if p = i then 1 else 0) + (if p+1 = i then 1 else 0)) % 2 = 0 := by
  revert p i
  decide +kernel

theorem cancel (n : ℕ) : Cancel (sites n) := by
  intro v kept
  have total := transport_parity n v
  simp only [port_first,port_last,Bool.false_eq_true,ite_false,ite_true,add_zero] at total
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  change (degree (R (2*n+1)) v + ((bottom n).contribution v +
    (topPole (2*n+1) 3).contribution v +
    ∑ p : Fin (n+1) × Bool, (transportSite n p.1 p.2).contribution v)) % 2 = 0
  rw [topPole_contribution,bottom_contribution]
  have ends : (0 : Row (2*n+1)) ≠ Fin.last (2*n+2) := by simp [Row,Fin.ext_iff]
  rcases v with ⟨r,i⟩ | pole
  · rw [row_degree]
    by_cases top : r = 0
    · subst r
      fin_cases i <;> simp [ends,Ne.symm ends] at total ⊢ <;> omega
    · by_cases last : r = Fin.last (2*n+2)
      · subst r
        have notBottom := kept (.inl true)
        change Sum.inl (Fin.last (2*n+2),i) ≠ (bottom n).hub at notBottom
        rw [bottom_hub] at notBottom
        have ik : i ≠ phase (n+1)+3 := by simpa only [ne_eq,Sum.inl.injEq,Prod.mk.injEq,true_and] using notBottom
        have arith := bottom_arithmetic (phase (n+1)) i ik
        simp [top,ends,Ne.symm ends] at total ⊢
        omega
      · simp [top,last,Ne.symm top,Ne.symm last] at total ⊢
        omega
  · cases pole
    · exact False.elim (kept (.inl false) rfl)
    · rw [degree_pole]
      simp only [Sum.inl_ne_inr,ite_false,Sum.inr.injEq,ite_true] at total ⊢
      change (5+(0+0+1+(0+0+0)+_)) % 2 = 0
      omega

end
end FourColor.FiveCylinder
