import Mettapedia.Combinatorics.WitnessRigidity.SpliceWeight

/-!
# Point masses detect failures of universal splicing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
open Finset CrossRead SkipLaw
open scoped Classical

noncomputable section

variable {I C : Type*} {X : I → Type*} {M : (∀ i, X i) → I → C}
variable {x y : ∀ i, X i} {p q : ∀ i, C → X i}

variable [Fintype I] [Fintype C] [∀ i, Fintype (X i)]

def atom (p : ∀ i, C → X i) (i : I) (c : C) (v : X i) : ℕ :=
  if v = p i c then 1 else 0

omit [Fintype I] [Fintype C] in
theorem atom_unit (p : ∀ i, C → X i) : UnitMass (atom p) := by
  intro i c
  simp [atom]

omit [Fintype C] [∀ i, Fintype (X i)] in
theorem atom_selected (M : (∀ i, X i) → I → C) (x : ∀ i, X i) (p : ∀ i, C → X i) :
    picked M (atom p) x = if FitsMask M x p then 1 else 0 := by
  split
  · next hx => exact prod_eq_one fun i _ => by simp [atom,hx i]
  · next hx =>
    unfold FitsMask at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact prod_eq_zero (mem_univ i) (by simp [atom,Ne.symm hi])

theorem resolves_iff_weights : Resolves M ↔
    ∀ w : ∀ i, C → X i → ℕ, UnitMass w → ∑ x, picked M w x = 1 := by
  refine ⟨fun h _ => h.conserve,?_⟩
  intro h p
  have hh := h _ (atom_unit p)
  simp_rw [atom_selected] at hh
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hh
  obtain ⟨x,hx⟩ := card_eq_one.mp hh
  have he (y) : FitsMask M y p ↔ y = x := by
    simpa using (show y ∈ univ.filter (fun u => FitsMask M u p) ↔ y ∈ ({x} : Finset _)
      by rw [hx])
  exact ⟨x,(he x).mpr rfl,fun y => (he y).mp⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.SpliceMasks
