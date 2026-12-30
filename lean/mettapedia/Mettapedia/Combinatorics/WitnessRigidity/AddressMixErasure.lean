import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthTriangle
import Mettapedia.Combinatorics.WitnessRigidity.AddressMixSample

/-!
# Two deterministic recovery guarantees from the same tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AddressMix
open Finset CrossRead
open scoped Classical

noncomputable section

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
variable {Y : Type} {d : ℕ} {u : Y → V}

variable [Fintype Y] {U : Finset Y}

theorem Balanced.map (h : Balanced u d) (p : V →ₗ[𝔽] W) (hp : Function.Surjective p) :
    Balanced (p ∘ u) d := by
  refine ⟨h.size,fun f hf a => h.small (f.comp p) (fun he => hf ?_) a⟩
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := hp w
  exact LinearMap.congr_fun he v

def signal (u : Y → V) (f : Module.Dual 𝔽 V) : Bits Y :=
  fun i => decide (f (u i) = 0)

theorem binary (a b : 𝔽) : decide (a = 0) ≠ decide (b = 0) ↔ a ≠ b := by decide +revert

theorem Balanced.distance (h : Balanced u d) {f g : Module.Dual 𝔽 V} (hne : f ≠ g) :
    220*d < AliasGrowth.dist (signal u f) (signal u g) := by
  have he : AliasGrowth.positions (signal u f) (signal u g) =
      univ.filter (fun i => ¬(f-g) (u i) = 0) := by
    ext i
    rw [AliasGrowth.differs]
    simp only [signal,binary,mem_filter,mem_univ,true_and,LinearMap.sub_apply,sub_eq_zero]
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => (f-g) (u i) = 0)
  rw [card_univ,h.size] at hc
  have ht := h.small (f-g) (sub_ne_zero.mpr hne) 0
  unfold cells at ht
  rw [AliasGrowth.dist,he]
  omega

theorem Balanced.not_three (h : Balanced u d) (hu : 175*d ≤ U.card)
    (f g : Module.Dual 𝔽 V) (hf : ∀ i ∈ U, f (u i) = 0) (hg : ∀ i ∈ U, g (u i) = 0)
    (ha : f ≠ 0) (hb : g ≠ 0) : f = g := by
  by_contra hn
  have hs (q : Module.Dual 𝔽 V) (hq : ∀ i ∈ U, q (u i) = 0) :
      AliasGrowth.positions (signal u 0) (signal u q) ⊆ Uᶜ := by
    intro i hi
    refine mem_compl.mpr (fun hm => AliasGrowth.differs.mp hi ?_)
    simp [signal,hq i hm]
  have ht := AliasGrowth.three (hs f hf) (hs g hg)
  rw [card_compl,h.size] at ht
  have := h.distance ha.symm
  have := h.distance hb.symm
  have := h.distance hn
  omega

theorem Balanced.rigid (h : Balanced u d) (hu : 280*d ≤ U.card)
    (f : Module.Dual 𝔽 V) (a : 𝔽) (hf : ∀ i ∈ U, f (u i) = a) : f = 0 := by
  by_contra hn
  apply (h.small f hn a).not_ge
  exact hu.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,hf i hi⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.AddressMix
