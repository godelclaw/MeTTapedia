import Mettapedia.Combinatorics.WitnessRigidity.PricedPatterns

/-!
# Representative width over a partition of continuations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I P : Type*} [Preorder P] {R : W → X → Prop}
variable {p : W → X → P} {t s : Finset W} {tag : X → I}

def slice (R : W → X → Prop) (tag : X → I) (i : I) (w : W) (x : X) :=
  tag x = i ∧ R w x

noncomputable def upperCost [Fintype I] (R : W → X → Prop) (p : W → X → P) (t : Finset W)
    (tag : X → I) := ∑ i, width (slice R tag i) p t

theorem upper [Fintype I] (R : W → X → Prop) (p : W → X → P)
    (t : Finset W) (tag : X → I) : width R p t ≤ upperCost R p t tag := by
  apply width_spec.mpr
  intro s sub
  choose d member size cover using fun i =>
    (width_spec (R := slice R tag i) (p := p) (t := t)).mp le_rfl s sub
  refine ⟨univ.biUnion d,biUnion_subset.mpr (fun i _ => member i),
    card_biUnion_le.trans (sum_le_sum (fun i _ => size i)),?_⟩
  intro w hw x hit
  obtain ⟨v,hv,ok,le⟩ := cover (tag x) w hw x ⟨rfl,hit⟩
  exact ⟨v,mem_biUnion.mpr ⟨_,mem_univ _,hv⟩,ok.2,le⟩

theorem restrict (i : I) (R : W → X → Prop) (p : W → X → P)
    (t : Finset W) (tag : X → I) : width (slice R tag i) p t ≤ width R p t := by
  apply width_le_iff.mpr
  intro s sub h
  apply card_le_width sub
  intro w hw
  obtain ⟨x,hit,only⟩ := h w hw
  exact ⟨x,hit.2,fun v hv ok => only v hv ⟨hit.1,ok⟩⟩

structure Localize (R : W → X → Prop) (p : W → X → P) (t : Finset W)
    (tag : X → I) (pin : I → W → W) : Prop where
  mem : ∀ i w, w ∈ t → pin i w ∈ t
  test : ∀ i w, w ∈ t → (∃ y, slice R tag i w y) → ∀ x, R (pin i w) x ↔ slice R tag i w x
  reflect : ∀ i w, w ∈ t → ∀ v, v ∈ t → ∀ x, slice R tag i w x → slice R tag i v x →
    p (pin i v) x ≤ p (pin i w) x → p v x ≤ p w x

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
