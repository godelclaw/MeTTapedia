import MettapediaFourColor.LocalPortTollRims

/-!
# Comparing payments at the same edge

Two rims rooted at their common spoke run in opposite directions
across the triangles. On the first side the extra pentagon test
reads the second predecessor on the opposite rim. On the other
side it reads the second successor.
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open Fin.NatCast

namespace View

def meet (v u : View) := v.fee u.y u.b

def across (v u : View) :=
  v.d = u.e ∧ u.d = v.e ∧ v.a = u.x ∧ v.x = u.a

def strip (v u : View) : Prop :=
  (v.a = 6 ∧ v.b = 6 ∧ v.c = 5 ∧
    ((u.y = 5 ∧ u.x = 6) ∨ (u.c = 5 ∧ u.y = 6 ∧ u.x = 6) ∨
      (u.b = 5 ∧ u.c = 6 ∧ u.y = 6 ∧ u.x = 6))) ∨
  (v.a = 6 ∧ v.b = 5 ∧ u.b = 5 ∧ u.c = 6 ∧ u.y = 6 ∧ u.x = 6)

def spoke (v u : View) : Prop :=
  v.a = 6 ∧ v.x = 5 ∧ u.a = 5 ∧ u.x = 6 ∧
    ((v.b = 5 ∧ u.y = 5) ∨ (v.z = 5 ∧ v.y = 6 ∧ u.y = 5) ∨
     (v.b = 5 ∧ u.b = 6 ∧ u.c = 6 ∧ u.y = 6))

instance (v u : View) : Decidable (across v u) := by unfold across; infer_instance
instance (v u : View) : Decidable (strip v u) := by unfold strip; infer_instance
instance (v u : View) : Decidable (spoke v u) := by unfold spoke; infer_instance

end View

def traverses (v u : View) :=
  v.strip u ∨ v.flip.strip u.flip ∨ u.strip v ∨ u.flip.strip v.flip

def enters (v u : View) := v.spoke u ∨ v.flip.spoke u.flip

instance (v u : View) : Decidable (traverses v u) := by unfold traverses; infer_instance
instance (v u : View) : Decidable (enters v u) := by unfold enters; infer_instance

def pointing (n m : ℕ) [NeZero n] :=
  ((valid n).map fun w => view w 0).filter fun v => v.e == m

def along (n m : ℕ) [NeZero n] [NeZero m] (P : View → View → Prop)
    [∀ v u, Decidable (P v u)] :=
  (pointing n m).all fun v => (pointing m n).all fun u =>
    (!decide (v.across u) || decide (v.meet u + u.meet v ≤ 0) || decide (P v u))

set_option maxRecDepth 32768
set_option Elab.async false
theorem sixes : along 6 6 traverses := by decide +kernel
theorem sevens : along 7 6 enters := by decide +kernel

theorem compared {n m : ℕ} [NeZero n] [NeZero m] {P : View → View → Prop}
    [∀ v u, Decidable (P v u)] (test : along n m P)
    {w : Rim n} {t : Rim m} (hw : Tagged w) (cw : clear w) (ht : Tagged t) (ct : clear t)
    (link : (view w 0).across (view t 0)) :
    (view w 0).meet (view t 0) + (view t 0).meet (view w 0) ≤ 0 ∨ P (view w 0) (view t 0) := by
  have one : view w 0 ∈ pointing n m :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨w,included hw cw,rfl⟩,beq_iff_eq.mpr link.2.1.symm⟩
  have two : view t 0 ∈ pointing m n :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t,included ht ct,rfl⟩,beq_iff_eq.mpr link.1.symm⟩
  have z := List.all_eq_true.mp (List.all_eq_true.mp test _ one) _ two
  simpa only [link,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq]
    using z

end FourColor.Augment.Local.Straight.Surround.Toll
