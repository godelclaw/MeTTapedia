import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionAverage

/-!
# Exact public-randomness success by a transitive random relabelling
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

variable {X Y P M Z Ω : Type}
variable {ok : X → Prop} {view : X → Y} {side : X → P}
variable [Fintype Y] [Fintype M] [Fintype Ω]
variable [Nonempty Y] [Nonempty M] [Nonempty Z]
variable {R : Y → Z → Prop} {s : ℝ}


structure Shuffle (R : Y → Z → Prop) where
  mix : Y → Y ≃ Y
  back : Y → Z → Z
  sound : ∀ y w z, R (mix y w) z → R y (back w z)

def uniformMass (Y : Type) [Fintype Y] (_ : Y) : ℝ := (Fintype.card Y : ℝ)⁻¹

theorem uniform_sum : ∑ w : Y, uniformMass Y w = 1 := by
  simp only [uniformMass,sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

omit [Nonempty Y] in
theorem realize_code (R : Y → Z → Prop) {D : Finset Z} (hd : D.card ≤ Fintype.card M) :
    ∃ (f : Y → M) (g : M → Z), ∀ y ∈ covered R D, R y (g (f y)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥D) ≤ Fintype.card M by simpa using hd)
  let g := Function.extend e (Subtype.val : ↥D → Z) (fun _ => Classical.arbitrary Z)
  have he (y) : ∃ m, y ∈ covered R D → R y (g m) := by
    by_cases h : y ∈ covered R D
    · obtain ⟨z,hz,hr⟩ := mem_covered.mp h
      refine ⟨e ⟨z,hz⟩,fun _ => ?_⟩
      unfold g
      rw [e.injective.extend_apply]
      exact hr
    exact ⟨Classical.arbitrary M,fun hy => False.elim (h hy)⟩
  choose f hf using he
  exact ⟨f,g,hf⟩

theorem Shuffle.attain (a : Shuffle R) (h : Attain M R s) :
    Direct M (Reliable R (uniformMass Y) s) := by
  obtain ⟨D,hd,hs⟩ := h
  obtain ⟨f,g,hg⟩ := realize_code R hd
  refine ⟨fun y w => f (a.mix y w),fun m w => a.back w (g m),fun y => ?_⟩
  unfold Reliable
  let v : ℝ := (Fintype.card Y : ℝ)⁻¹
  calc
    s ≤ (covered R D).card * v := by
      rw [mul_comm] at hs
      exact (le_div_iff₀ (by positivity : 0 < (Fintype.card Y : ℝ))).mpr hs |>.trans_eq
        (div_eq_mul_inv _ _)
    _ = ∑ z : Y, if z ∈ covered R D then v else 0 := by
      rw [← sum_filter]
      simp [nsmul_eq_mul]
    _ = ∑ w : Y, if a.mix y w ∈ covered R D then v else 0 :=
      (Equiv.sum_comp (a.mix y) (fun z => if z ∈ covered R D then v else 0)).symm
    _ ≤ _ := by
      refine sum_le_sum fun w _ => ?_
      dsimp only [uniformMass]
      split
      · rename_i hw
        rw [ite_eq_left (a.sound _ _ _ (hg _ hw))]
      split <;> positivity

theorem Shuffle.sharp (a : Shuffle R) (h : FixedSection ok view side) :
    Protocol ok view side M (Reliable R (uniformMass Y) s) ↔ Attain M R s := by
  constructor
  · exact h.bound R _ (fun _ => by unfold uniformMass; positivity) uniform_sum s
  exact fun hs => (h.transfer _ _).mpr (a.attain hs)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
