import Mettapedia.Combinatorics.WitnessRigidity.KernelLiftProfiles

/-!
# When hiding information maintains exact balance
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.KernelLift
open Finset JointTest LinearBudget
open scoped Classical

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

noncomputable section

variable {P : I → ℝ} {Q : J → ℝ} {w : I × J → ℝ}
variable {p : X → ℝ} {q : Y → ℝ} {f : X × Y → ℝ}
variable {r : I → X → ℝ} {s : J → Y → ℝ}
variable {K : I × J → X × Y → ℝ}
variable {α : X → I} {β : Y → J} {g : I × J → ℝ}
variable {D T : Type*} {u : X → D} {a : X → ℝ}

/-- All observed classes have zero signed total. The observation
alphabet may be infinite. -/
def Balanced (p : X → ℝ) (u : X → D) (a : X → ℝ) :=
  ∀ c : D → ℝ, mean p (fun x => a x * c (u x)) = 0

omit [Fintype I] in
theorem Balanced.coarsen (h : Refines α u) (ha : Balanced p α a) :
    Balanced p u a := by
  intro c
  let L (i : I) := ∃ x, α x = i
  let v (i : I) := if he : L i then c (u (Classical.choose he)) else 0
  have he (x : X) : c (u x) = v (α x) := by
    have hh : L (α x) := ⟨x,rfl⟩
    simp only [v,dite_eq_left hh]
    exact congrArg c (h _ _ (Classical.choose_spec hh).symm)
  simp_rw [he]
  exact ha v

theorem Split.balance (ha : Split p α P r) :
    Balanced p α a ↔ ∀ i, mean (r i) a = 0 := by
  have he (c : I → ℝ) : mean p (fun x => a x * c (α x)) =
      mean (fun i => P i * mean (r i) a) c := by
    rw [← ha.restore,integrate]
    apply sum_congr rfl
    intro i _
    change P i * mean (r i) (fun x => a x * c (α x)) = _
    rw [mul_assoc,mean,mean,sum_mul]
    apply congrArg
    apply sum_congr rfl
    intro x _
    rcases ((ha.localLaw i).nn x).eq_or_lt with hx|hx
    · simp [← hx]
    · rw [ha.visible i x hx,mul_assoc]
  constructor
  · intro h i
    have hh := (he (point i)).symm.trans (h _)
    simp [mean,point,mul_ite] at hh
    exact hh.resolve_left (ha.full i).ne'
  · intro h c
    rw [he]
    simp only [h]
    simp [mean]

omit [Fintype J] in
theorem Balanced.piece (ha : Split p α P r) (h : Balanced p α a) (hk : Local r s K)
    {V : Y → Prop} {W : J → Prop} (hv : Reads s V W) :
    pull K (tensor a (bit V)) = 0 := by
  rw [hk.window hv]
  ext ⟨i,j⟩
  simp [tensor,pull,ha.balance.mp h]

omit [Fintype I] in
theorem Balanced.other (hb : Split q β Q s) {b : Y → ℝ} (h : Balanced q β b) (hk : Local r s K)
    {U : X → Prop} {W : I → Prop} (hu : Reads r U W) :
    pull K (tensor (bit U) b) = 0 := by
  rw [hk.other hu]
  ext ⟨i,j⟩
  simp [tensor,pull,hb.balance.mp h]

end

end Mettapedia.Combinatorics.WitnessRigidity.KernelLift
