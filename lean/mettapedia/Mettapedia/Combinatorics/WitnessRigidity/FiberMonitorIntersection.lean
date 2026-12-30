import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorBinary

/-!
# The intersection of the two attainable sets measures the live constraints
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


variable {I Q A : Type} [Fintype I] {G : I → I → Prop} {side : I → Bool}
variable {M : Machine I Q} {q l b r : ℕ} {f g : Test I}

variable {B : Type} {v : I → B} {U V : Finset I} {x y : Bits I} {i : I} {a : B}

variable [AddCancelCommMonoid B]

theorem Binary.translate (hv : Binary v) {b : B} (hb : b ∈ feasible v a U) :
    feasible v a U = (forms v Uᶜ ∩ forms v U).image (fun c => b+c) := by
  obtain ⟨hl,d,hd,he⟩ := mem_filter.mp hb
  ext c
  rw [mem_image,feasible,mem_filter]
  constructor
  · rintro ⟨hc,e,hk,hf⟩
    have hh : b+c = d+e := by
      apply add_left_cancel (a := d+e)
      calc
        _ = (b+d)+(c+e) := by ac_rfl
        _ = (d+d)+(e+e) := by
          rw [he,hf,hv.twice hd,hv.twice hk,← he]
          rw [add_add_add_comm,hv.twice hl,hv.twice hd]
        _ = _ := by ac_rfl
    refine ⟨b+c,mem_inter.mpr ⟨hv.add hl hc,hh.symm ▸ hv.add hd hk⟩,?_⟩
    rw [← add_assoc,hv.twice hl,zero_add]
  rintro ⟨e,he',rfl⟩
  obtain ⟨hf,hg⟩ := mem_inter.mp he'
  exact ⟨hv.add hl hf,d+e,hv.add hd hg,by rw [add_add_add_comm,hv.twice hf,add_zero,he]⟩

theorem Binary.exact (hv : Binary v) (hx : cell v a x) (U : Finset I) :
    ((menu (cell v a) U).filter (fun f => ∃ y, f y)).card =
      (forms v Uᶜ ∩ forms v U).card := by
  rw [count,hv.translate (solution hx U)]
  exact card_image_of_injective _ fun _ _ he => add_left_cancel he

theorem Binary.width (hv : Binary v) (a : B) (h : ∀ U, (forms v Uᶜ ∩ forms v U).card < b) :
    Width (cell v a) b := by
  intro U
  rw [exact_card]
  have he : (feasible v a U).card ≤ (forms v Uᶜ ∩ forms v U).card := by
    rcases (feasible v a U).eq_empty_or_nonempty with ht|⟨c,hc⟩
    · simp [ht]
    rw [hv.translate hc]
    exact card_image_le
  have hh := h U
  split <;> omega
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
