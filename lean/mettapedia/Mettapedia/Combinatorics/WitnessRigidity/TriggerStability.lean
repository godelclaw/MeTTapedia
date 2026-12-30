import Mettapedia.Combinatorics.WitnessRigidity.TriggerDistance

/-!
# Reducing distance estimates to the individually prohibited coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
open Finset Rigidity
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I] {S T U E R : Finset I} {i j : I}
variable {x : Pair I} {F G : Finset (Finset I)} {H : Finset I → Prop}

variable {V : Finset (Finset I)} {L : Finset I} {P Q D : Finset I}


def prohibited (S : Finset I) (H : Finset I → Prop) := S.filter fun i => ¬ H {i}

def StabilityAt (P : Finset I) (a b : ℕ) :=
  ∀ G ⊆ P.powerset, ∃ R ⊆ P, b * distance G R.powerset ≤ a * defect P G

omit [Fintype I] in
theorem prohibited_in (S : Finset I) (H : Finset I → Prop) : prohibited S H ⊆ S :=
  filter_subset _ _

omit [Fintype I] in
theorem allowed_in (h : P = prohibited S H) (hr : R ⊆ P) :
    Supports S H (R ∪ (S \ P)) := by
  subst P
  refine ⟨union_subset (hr.trans (prohibited_in _ _)) sdiff_subset,fun i hi hs => ?_⟩
  exact mem_union_right _ (mem_sdiff.mpr ⟨hi,fun hh => (mem_filter.mp hh).2 hs⟩)

theorem mixed (hf : F ⊆ S.powerset) (h : P = prohibited S H)
    (hh : Antitone H) (he : H ∅) :
    2^(S \ P).card * defect P (restrictTo P F) + (holes S P F).card ≤
      best S H - total S F H := by
  have hp : P = S.filter fun i => {i} ∉ S.powerset.filter H := by
    rw [h,prohibited]
    exact filter_congr fun _ hi => by simp [hi]
  rw [← possible_eq hf hh,maximum_by_active,← space,← shortfall]
  exact projection_loss hf (filter_subset _ _) (mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),he⟩) hp

theorem scaled_bound {u v w a b t k : ℕ}
    (hu : u ≤ t + k*v) (hab : b ≤ a)
    (h : b*v ≤ a*w) : b*u ≤ a*(k*w + t) := by
  calc
    b*u ≤ b*(t+k*v) := Nat.mul_le_mul_left b hu
    _ = b*t + k*(b*v) := by ring
    _ ≤ a*t + k*(a*w) := Nat.add_le_add (Nat.mul_le_mul_right _ hab) (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

theorem stability {a b : ℕ} (hf : F ⊆ S.powerset) (h : P = prohibited S H)
    (hh : Antitone H) (he : H ∅) (hab : b ≤ a) (hc : StabilityAt P a b) :
    ∃ U, Supports S H U ∧ b * distance F U.powerset ≤ a * (best S H - total S F H) := by
  obtain ⟨R,hr,hd⟩ := hc _ (restricted_in P F)
  have hp : P ⊆ S := h.symm ▸ prohibited_in _ _
  exact ⟨_,allowed_in h hr,(scaled_bound (lift_cube hf hp hr) hab hd).trans
    (Nat.mul_le_mul_left a (mixed hf h hh he))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger.Filters
