import Mettapedia.Combinatorics.WitnessRigidity.FiberReserveGrowth

/-!
# Every informative insertion doubles the number of parity answers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
open Finset CrossRead SkipProgram ResidualMemory FiberMonitor
open scoped Classical

noncomputable section


variable {I Q B : Type} {M : Machine I Q} {q : Q} {x y : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {U V : Finset I}

variable [Fintype I] [AddCancelCommMonoid B] {v : I → B} {a s : B} {S T : Finset I}

theorem doubling (hv : Binary v) (hi : i ∉ S)
    (he : forms v (insert i S) ≠ forms v S) :
    (forms v (insert i S)).card = (forms v S).card * 2 := by
  rw [new_forms v hi] at he ⊢
  let T := forms v S
  have hn : v i ∉ T := by
    intro hm
    apply he
    exact union_eq_left.mpr (image_subset_iff.mpr fun _ h => hv.add hm h)
  have hd : Disjoint T (T.image (fun b => v i + b)) := by
    apply disjoint_left.mpr
    intro b hb he
    obtain ⟨c,hc,rfl⟩ := mem_image.mp he
    have hh := hv.add hb hc
    rw [add_assoc,hv.twice hc,add_zero] at hh
    exact hn hh
  rw [card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ h => add_left_cancel h),
    mul_two]

theorem parity_rank (hv : Binary v) :
    Ranked (forms v) (fun U => Nat.log 2 (forms v U).card) := by
  refine ⟨fun h hi hj => update_forms v h hi hj,?_⟩
  intro U i hi he
  have hp := card_pos.mpr (show (forms v U).Nonempty from ⟨_,zero_mem _ _⟩)
  rw [doubling hv hi he,Nat.log_mul_base (by decide) hp.ne']
  exact Nat.lt_succ_self _

theorem sufficient (hx : cell v a x) (h : forms v (S \ U) = forms v Uᶜ) :
    (check v a S).mark U x ≠ none := by
  have hh : tally v Uᶜ x ∈ forms v (S \ U) := h.symm ▸ mem_forms.mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := mem_forms.mp hh
  apply kept.mpr
  refine ⟨sdiff_subset,y,?_⟩
  change tally v U x + tally v (S \ U) y = a
  rw [hy,add_comm,← tally_total]
  exact hx
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberReserve
