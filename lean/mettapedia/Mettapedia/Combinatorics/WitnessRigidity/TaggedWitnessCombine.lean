import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessMaximum

/-!
# Combining price choices on distinct groups of continuations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I : Type*} {R : W → X → Prop} {tag : X → I}
variable {t : Finset W} {pin : I → W → W}

variable {P : Type*} [Preorder P] {d : I → Finset W} {p : I → W → P}

def pinned (pin : I → W → W) (z : Σ _ : I, W) := pin z.1 z.2

theorem Pins.collision (h : Pins R t tag pin) (sub : ∀ i, d i ⊆ t)
    (test : ∀ i, Private (slice R tag i) (fixed (p i)) (d i))
    {i j : I} {w v : W} (hw : w ∈ d i) (hv : v ∈ d j)
    (eq : pin i w = pin j v) (le : p j v ≤ p i w) : i = j ∧ w = v := by
  obtain ⟨x,hit,only⟩ := test i w hw
  obtain ⟨y,hit',_⟩ := test j v hv
  have left := h.test i w (sub _ hw) ⟨x,hit⟩
  have right := h.test j v (sub _ hv) ⟨y,hit'⟩
  have same := (right x).mp (eq ▸ (left x).mpr hit)
  have ij := hit.1.symm.trans same.1
  subst j
  exact ⟨rfl,(only v hv same le).symm⟩

variable [Fintype I] [Nonempty P]

theorem Pins.image_le (h : Pins R t tag pin) (sub : ∀ i, d i ⊆ t)
    (test : ∀ i, Private (slice R tag i) (fixed (p i)) (d i)) :
    ((univ.sigma d).image (pinned pin)).card ≤ best P R t := by
  let f := pinned pin
  let full := univ.sigma d
  have sur : Set.SurjOn f full (full.image f) := by
    intro w hw
    exact mem_image.mp hw
  obtain ⟨S,smaller,inj,same⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ sur
  let g : S → W := fun z => f z.val
  have gi : Function.Injective g := fun a b eq => Subtype.ext (inj a.property b.property eq)
  let price : W → P := Function.extend g (fun z => p z.val.1 z.val.2)
    (fun _ => Classical.arbitrary P)
  have agree (i w) (hw : (⟨i,w⟩ : Σ _ : I, W) ∈ S) : price (pin i w) = p i w :=
    gi.extend_apply _ _ (⟨⟨i,w⟩,hw⟩ : S)
  have ok : S.image f ⊆ t := by
    intro w hw
    obtain ⟨⟨i,w⟩,mem,rfl⟩ := mem_image.mp hw
    exact h.mem i w (sub i (mem_sigma.mp (smaller mem)).2)
  have priv : Private R (fixed price) (S.image f) := by
    intro a ha
    obtain ⟨⟨i,w⟩,hw,rfl⟩ := mem_image.mp ha
    have wi : w ∈ d i := (mem_sigma.mp (smaller hw)).2
    obtain ⟨x,hit,only⟩ := test i w wi
    refine ⟨x,(h.test i w (sub _ wi) ⟨x,hit⟩ x).mpr hit,?_⟩
    intro b hb e le
    obtain ⟨⟨j,v⟩,hv,rfl⟩ := mem_image.mp hb
    have vj : v ∈ d j := (mem_sigma.mp (smaller hv)).2
    have seen := (h.test j v (sub _ vj) ⟨_,(test j v vj).choose_spec.1⟩ x).mp e
    have ij := hit.1.symm.trans seen.1
    subst j
    change price (pin i v) ≤ price (pin i w) at le
    rw [agree _ _ hv,agree _ _ hw] at le
    rw [only v vj seen le]
  have result := (card_le_width ok priv).trans (le_best _ _ price)
  rw [same] at result
  exact result

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
