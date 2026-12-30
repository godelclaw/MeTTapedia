import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderTypes

/-!
# Selecting a simple directed cycle from a balanced transition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


structure Cycle (R : X → X → Prop) where
  nodes : Finset X
  alive : nodes.Nonempty
  step : Equiv.Perm ↥nodes
  moves : ∀ a, step a ≠ a
  edge : ∀ a : ↥nodes, R a (step a)
  connected : ∀ P : ↥nodes → Prop, (∃ i, P i) → (∀ i, P i → P (step i)) → ∀ i, P i

def Cycle.weight (C : Cycle R) (c : X → X → ℝ) :=
  ∑ a : ↥C.nodes, c a (C.step a)

theorem Cycle.two (C : Cycle R) : 2 ≤ C.nodes.card := by
  obtain ⟨x,hx⟩ := C.alive
  let a : ↥C.nodes := ⟨x,hx⟩
  have hn : (C.step a).val ≠ a.val := fun e => C.moves a (Subtype.ext e)
  have he : {(C.step a).val,a.val} ⊆ C.nodes := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact (C.step a).property
    exact a.property
  simpa [hn] using card_le_card he

theorem Cycle.const (C : Cycle R) {Y : Type*} (v : ↥C.nodes → Y)
    (h : ∀ i, v (C.step i) = v i) (x y) : v x = v y :=
  C.connected (fun i => v i = v y) ⟨y,rfl⟩ (fun i hi => (h i).trans hi) x

theorem choose_cycle {S : Finset X} (hn : S.Nonempty) (g : X → X)
    (hg : ∀ i ∈ S, g i ∈ S) (hm : ∀ i ∈ S, g i ≠ i) (hr : ∀ i ∈ S, R i (g i)) :
    ∃ C : Cycle R, C.nodes ⊆ S ∧ ∀ i, (C.step i).val = g i := by
  let A := S.powerset.filter fun T => T.Nonempty ∧ ∀ i ∈ T, g i ∈ T
  have hh : S ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hn,hg⟩
  obtain ⟨T,ht,least⟩ := exists_min_image A Finset.card ⟨S,hh⟩
  obtain ⟨ht,he,hf⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ht
  have min (U : Finset X) (hu : U ⊆ T) (hn : U.Nonempty) (hc : ∀ i ∈ U, g i ∈ U) :
      U = T := eq_of_subset_of_card_le hu
    (least U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans sub),hn,hc⟩))
  let p : ↥T → ↥T := fun i => ⟨g i,hf i i.property⟩
  have sur : Function.Surjective p := by
    have him : T.image g ⊆ T := image_subset_iff.mpr hf
    have hu := min _ him (he.image g) (fun i hi => mem_image_of_mem g (him hi))
    intro i
    obtain ⟨a,ha,eq⟩ := mem_image.mp (show i.val ∈ T.image g by rw [hu];exact i.property)
    exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  have hc : ∀ P : ↥T → Prop, (∃ i, P i) → (∀ i, P i → P (e i)) → ∀ i, P i := by
    rintro P ⟨i,hi⟩ hp j
    let U := (univ.filter P).image (fun i : ↥T => i.val)
    have hU : U ⊆ T := image_subset_iff.mpr fun i _ => i.property
    have hne : U.Nonempty := ⟨i,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
    have hcl : ∀ a ∈ U, g a ∈ U := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨e b,mem_filter.mpr ⟨mem_univ _,hp b (mem_filter.mp hb).2⟩,rfl⟩
    have eq := min _ hU hne hcl
    obtain ⟨b,hb,hbj⟩ := mem_image.mp (show j.val ∈ U by rw [eq];exact j.property)
    exact (Subtype.ext hbj : b = j) ▸ (mem_filter.mp hb).2
  exact ⟨⟨T,he,e,fun a ha => hm _ (sub a.property) (congrArg Subtype.val ha),
    fun a => hr _ (sub a.property),hc⟩,sub,fun _ => rfl⟩
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
