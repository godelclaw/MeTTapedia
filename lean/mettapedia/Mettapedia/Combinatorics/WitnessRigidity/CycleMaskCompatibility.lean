import Mettapedia.Combinatorics.WitnessRigidity.CycleMaskRows

/-!
# Both mask orientations detect exactly the unions of cycles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleMask
open Finset OrderedBlocks BlockMobius Equiv
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

variable {p : Parts I} {σ : Perm I} {b : Finset I}

omit [Fintype I] in
theorem reflects (h : stable σ b) {i : I} (a : σ i ∈ b) : i ∈ b := by
  have e : b.image σ = b := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective b σ.injective).ge
    intro j hj
    obtain ⟨k,u,rfl⟩ := mem_image.mp hj
    exact h _ u
  obtain ⟨k,v,g⟩ := mem_image.mp (show σ i ∈ b.image σ by rwa [e])
  rwa [← σ.injective g]

theorem cycles (hp : p ∈ families I) : passes p σ ↔ compatible p σ := by
  constructor
  · intro h
    have a : ∀ b ∈ p, stable σ b := fun b hb i hi =>
      unique hp hb hi (inside h (covered.mpr ⟨b,hb,hi⟩)).2
    refine ⟨?_,a⟩
    ext i
    rw [Perm.mem_support]
    refine ⟨fun g => (inside h g).1,fun v => ?_⟩
    by_contra e
    obtain ⟨b,t,u⟩ := covered.mp ((outside h e).resolve_left v)
    exact e (covered.mpr ⟨b,t,reflects (a _ t) u⟩)
  rintro ⟨e,g⟩ i
  by_cases a : i ∈ cover p
  · obtain ⟨b,t,u⟩ := covered.mp a
    rw [accepts,ite_eq_left a]
    rw [e,Perm.mem_support] at a
    exact ⟨a,b,t,u,g _ t _ u⟩
  rw [accepts,ite_eq_right a]
  rw [e,Perm.mem_support] at a
  exact Or.inl (not_ne_iff.mp a)

theorem reversed : compatible p σ⁻¹ ↔ compatible p σ := by
  rw [compatible,compatible,Perm.support_inv]
  refine and_congr_right fun _ => ⟨fun h b a i hi => ?_,fun h b a i hi => ?_⟩
  · exact reflects (h _ a) (by simpa using hi)
  exact reflects (h _ a) (by simpa using hi)

theorem project (σ : Perm I) (p : Parts I) :
    (∏ i, mask p (σ i) i) = ∏ i, mask p i (σ⁻¹ i) := by
  simpa using Equiv.prod_comp σ (fun i => mask p i (σ⁻¹ i))

theorem cycle_test (hp : p ∈ families I) :
    (∏ i, mask p (σ i) i) = 1 ↔ compatible p σ := by
  rw [project,entry,← reversed,← cycles hp]
  split <;> simp_all

end

end Mettapedia.Combinatorics.WitnessRigidity.CycleMask
