import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderHitting

/-!
# A short list of bijections preserves every attainable equality of two labelings
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

namespace Pairing

variable {I H P K U V W X Y : Type*} {n a b : ℕ}

variable [Fintype U] [Fintype V] [Fintype W]

def matchesAt (u : U → W) (v : V → W) := univ.filter (fun e : U ≃ V => v ∘ e = u)

omit [Fintype W] in
theorem orbit (u : U → W) (v : V → W) (e : U ≃ V) (he : v ∘ e = u) (w : U → W) :
    (matchesAt w v).card ≤ (matchesAt u v).card := by
  rcases (matchesAt w v).eq_empty_or_nonempty with h|⟨t,ht⟩
  · simp [h]
  let g (s : U ≃ V) := (e.trans t.symm).trans s
  have hi : Function.Injective g := by
    intro s t' he
    ext x
    obtain ⟨z,rfl⟩ := (e.trans t.symm).surjective x
    exact DFunLike.congr_fun he z
  rw [← card_image_of_injective _ hi]
  apply card_le_card
  apply image_subset_iff.mpr
  intro s hs
  have hw : v ∘ s = v ∘ t := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [← he]
  funext x
  simpa [g] using congrFun hw (t.symm (e x))

theorem density (u : U → W) (v : V → W) (e : U ≃ V) (he : v ∘ e = u) :
    Fintype.card (U ≃ V) ≤ Fintype.card W ^ Fintype.card U * (matchesAt u v).card := by
  have hh := card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := fun s : U ≃ V => v ∘ s) (fun _ _ => mem_univ _)
  have hl := hh.le.trans (sum_le_sum fun w _ => orbit u v e he w)
  simpa only [card_univ,sum_const,smul_eq_mul,Fintype.card_fun] using hl

theorem simultaneous [Fintype X] [Nonempty X] (u : X → U → W) (v : X → V → W)
    (he : ∀ x, ∃ e : U ≃ V, v x ∘ e = u x) (hb : Fintype.card X < 2 ^ b) :
    ∃ (g : Fin (Fintype.card W ^ Fintype.card U * b) → U ≃ V)
      (f : X → Fin (Fintype.card W ^ Fintype.card U * b)), ∀ x, v x ∘ g (f x) = u x := by
  choose e he using he
  let _ : Nonempty (U ≃ V) := ⟨e (Classical.arbitrary X)⟩
  obtain ⟨g,hg⟩ := hit (S := fun x => matchesAt (u x) (v x))
    (fun x => density _ _ _ (he x)) hb
  choose f hf using hg
  exact ⟨g,f,fun x => (mem_filter.mp (hf x)).2⟩

end Pairing
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
