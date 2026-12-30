import Mettapedia.Combinatorics.WitnessRigidity.AddressMixErasure

/-!
# Rank after deletion and recovery with a parity bit
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
variable {Y : Type} {d : ℕ} {u : Y → V}

variable [Fintype Y] {U : Finset Y}

def combine (u : Y → V) (U : Finset Y) : (Y → 𝔽) →ₗ[𝔽] V where
  toFun x := ∑ j ∈ U, x j • u j
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [smul_sum,mul_smul]

omit [Fintype Y] in
theorem column {j : Y} (hj : j ∈ U) :
    u j ∈ LinearMap.range (combine u U) := by
  refine ⟨fun i => if i = j then 1 else 0,?_⟩
  change (∑ i ∈ U, (if i = j then (1:𝔽) else 0) • u i) = _
  rw [sum_eq_single_of_mem j hj]
  · simp
  intro i _ h
  simp [h]

omit [Fintype Y] in
theorem kills {f : Module.Dual 𝔽 V}
    (h : f ∈ (LinearMap.range (combine u U)).dualAnnihilator) (j : Y) (hj : j ∈ U) :
    f (u j) = 0 :=
  (Submodule.mem_dualAnnihilator _).mp h _ (column hj)

theorem Balanced.kernel (h : Balanced u d) (hu : 175*d ≤ U.card)
    (f g : (LinearMap.range (combine u U)).dualAnnihilator)
    (hf : f ≠ 0) (hg : g ≠ 0) : f = g := by
  apply Subtype.ext
  exact h.not_three hu f.val g.val (kills f.property) (kills g.property)
    (fun e => hf (Subtype.ext e)) (fun e => hg (Subtype.ext e))

def withParity (u : Y → V) (i : Y) : 𝔽 × V := (1, u i)

theorem Balanced.zero (h : Balanced u d) (hu : 280*d ≤ U.card) (hd : 0 < d)
    (f : Module.Dual 𝔽 (𝔽 × V)) (hf : ∀ i ∈ U, f (withParity u i) = 0) :
    f = 0 := by
  let g := f.comp (LinearMap.inr 𝔽 𝔽 V)
  have he (v : V) : f (1,v) = f (1,0) + g v := by
    change _ = _ + f (0,v)
    rw [← map_add]
    simp
  have hg : g = 0 := by
    refine h.rigid hu g (-f (1,0)) (fun i hi => ?_)
    have := hf i hi
    rw [withParity,he] at this
    exact eq_neg_of_add_eq_zero_right this
  have hv (v : V) : f (0,v) = 0 := LinearMap.congr_fun hg v
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < U.card)
  have hh := hf i hi
  rw [withParity,he,hg,LinearMap.zero_apply,add_zero] at hh
  apply LinearMap.ext
  rintro ⟨a,v⟩
  change f (a,v) = 0
  rcases (show ∀ a : 𝔽, a = 0 ∨ a = 1 by decide) a with rfl|rfl
  · exact hv _
  rw [he,hg,LinearMap.zero_apply,hh,add_zero]

theorem Balanced.onto [Fintype V] (h : Balanced u d) (hu : 280*d ≤ U.card) (hd : 0 < d) :
    Function.Surjective (combine (withParity u) U) := by
  let T := LinearMap.range (combine (withParity u) U)
  have he : T.dualAnnihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    exact h.zero hu hd f (kills hf)
  have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq T
  rw [he,finrank_bot,add_zero] at hr
  exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hr)

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
