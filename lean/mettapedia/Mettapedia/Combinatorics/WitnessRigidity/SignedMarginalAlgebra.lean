import Mettapedia.Combinatorics.WitnessRigidity.SignedMarginalCoordinates

/-!
# Common references give a representation of the lattice of visible sets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
open Finset LocalDistribution
open scoped Classical

variable {V A M : Type*} [Fintype V] [DecidableEq V] [Fintype A] [AddCommGroup M]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → M}

noncomputable section

variable {F : Visible V} {p q : Data V A M}
variable {H : Visible V} {u v : (V → A) → M} {e : V → A}

omit [Fintype V] [DecidableEq V] in
theorem Lower.meet (hf : Lower F) (hh : Lower H) : Lower (F ⊓ H) := by
  intro s t h ha
  exact ⟨hf h ha.1,hh h ha.2⟩

omit [Fintype V] [DecidableEq V] in
theorem Lower.join (hf : Lower F) (hh : Lower H) : Lower (F ⊔ H) := by
  intro s t h ha
  exact Or.imp (hf h) (hh h) ha

theorem meet (d : V → A) (F H : Visible V) (w : (V → A) → M) :
    project d F (project d H w) = project d (F ⊓ H) w := by
  apply moments_injective d
  intro a
  change zeta d _ a = zeta d _ a
  simp only [zeta_project,Pi.inf_apply,inf_Prop_eq]
  split_ifs <;> tauto

theorem commute (d : V → A) (F H : Visible V) (w : (V → A) → M) :
    project d F (project d H w) = project d H (project d F w) := by
  rw [meet,meet,inf_comm]

theorem join (d : V → A) (F H : Visible V) (w : (V → A) → M) :
    project d (F ⊔ H) w + project d (F ⊓ H) w = project d F w + project d H w := by
  apply (coordinates d).injective
  simp only [map_add]
  funext a
  simp only [Pi.add_apply,coordinates,AddEquiv.coe_mk,Equiv.coe_fn_mk,zeta_project,
    Pi.inf_apply,Pi.sup_apply,inf_Prop_eq,sup_Prop_eq]
  by_cases hf : F (support d a) <;> by_cases hh : H (support d a) <;> simp [hf,hh]

theorem all (d : V → A) (w : (V → A) → M) : project d ⊤ w = w :=
  (fixed_iff (fun _ _ _ _ => trivial) d w).mpr (fun _ hn => (hn trivial).elim)

theorem project_zero (d : V → A) (F : Visible V) : project d F (0 : (V → A) → M) = 0 := by
  apply moments_injective d
  intro a
  change zeta d _ a = zeta d _ a
  rw [zeta_project]
  simp [zeta,observe]

theorem project_add (d : V → A) (F : Visible V) (u v : (V → A) → M) :
    project d F (u + v) = project d F u + project d F v := by
  apply moments_injective d
  intro a
  change zeta d _ a = zeta d _ a
  have ha (r s : (V → A) → M) : zeta d (r + s) = zeta d r + zeta d s :=
    (coordinates d).map_add r s
  rw [zeta_project,ha,ha,Pi.add_apply,Pi.add_apply,zeta_project,zeta_project]
  split <;> simp

end

end Mettapedia.Combinatorics.WitnessRigidity.SignedMarginal
