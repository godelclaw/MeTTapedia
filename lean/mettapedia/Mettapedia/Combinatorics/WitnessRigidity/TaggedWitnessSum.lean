import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessWidth

/-!
# Localizing rows without creating price comparisons makes widths additive
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I P : Type*} [Preorder P] {R : W → X → Prop}
variable {p : W → X → P} {t s : Finset W} {tag : X → I}

variable {pin : I → W → W} {d : I → Finset W}

theorem Localize.unique (h : Localize R p t tag pin) (sub : ∀ i, d i ⊆ t)
    (test : ∀ i, Private (slice R tag i) p (d i)) (i) (w) (hw : w ∈ d i) :
    ∃ x, R (pin i w) x ∧ ∀ j v, v ∈ d j → R (pin j v) x →
      p (pin j v) x ≤ p (pin i w) x → j = i ∧ v = w := by
  obtain ⟨x,hit,only⟩ := test i w hw
  refine ⟨x,(h.test i w (sub _ hw) ⟨_,hit⟩ x).mpr hit,?_⟩
  intro j v hv ok le
  have act := (h.test j v (sub _ hv)
    ⟨_,(test j v hv).choose_spec.1⟩ x).mp ok
  have ji := act.1.symm.trans hit.1
  subst j
  exact ⟨rfl,only v hv act (h.reflect i w (sub _ hw) v (sub _ hv) x hit act le)⟩

theorem Localize.lower [Fintype I] (h : Localize R p t tag pin) :
    upperCost R p t tag ≤ width R p t := by
  choose d sub test size using fun i => width_attained (slice R tag i) p t
  let f : (Σ _ : I, W) → W := fun z => pin z.1 z.2
  let a := univ.sigma d
  have member : a.image f ⊆ t := by
    intro u hu
    obtain ⟨⟨i,w⟩,hw,rfl⟩ := mem_image.mp hu
    exact h.mem i w (sub i (mem_sigma.mp hw).2)
  have separate := h.unique sub test
  have inj : Set.InjOn f a := by
    rintro ⟨i,w⟩ hw ⟨j,v⟩ hv e
    obtain ⟨x,hit,only⟩ := separate i w (mem_sigma.mp hw).2
    change pin i w = pin j v at e
    obtain ⟨rfl,rfl⟩ := only j v (mem_sigma.mp hv).2 (e ▸ hit) (by rw [e])
    rfl
  have privateRows : Private R p (a.image f) := by
    intro u hu
    obtain ⟨⟨i,w⟩,hw,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hit,only⟩ := separate i w (mem_sigma.mp hw).2
    refine ⟨x,hit,?_⟩
    intro v hv ok le
    obtain ⟨⟨j,z⟩,hz,rfl⟩ := mem_image.mp hv
    obtain ⟨rfl,rfl⟩ := only j z (mem_sigma.mp hz).2 ok le
    rfl
  have bound := card_le_width member privateRows
  rw [card_image_of_injOn inj] at bound
  simpa only [a,card_sigma,size,upperCost] using bound

theorem Localize.exact [Fintype I] (h : Localize R p t tag pin) :
    width R p t = ∑ i, width (slice R tag i) p t :=
  le_antisymm (upper _ _ _ _) h.lower

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
