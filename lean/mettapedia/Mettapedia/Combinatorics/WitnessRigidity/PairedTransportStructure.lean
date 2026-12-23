import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportThreshold
import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportSharp

/-!
# All pair-observation systems attaining full saving contain the same type of model
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {I X : Type*} [Fintype I] [Fintype X] {Z : I → Type*}
variable {f : ∀ i, X → Z i}

theorem image_full {Y : Type*} [Fintype Y] [Nonempty Y]
    (hk : 1 < Fintype.card I) {σ : Palette I Y} (h : Simple σ)
    {g : Bool × Y → X} (hg : Function.Injective g)
    {d : I → X → X → ℝ} (hd : ∀ i x y, d i (g x) (g y) = views σ i x y) :
    ∃ s t : Finset X, s.Nonempty ∧ s.card = t.card ∧
      saving d (uniform s) (uniform t) = (Fintype.card I : ℝ)-1 := by
  let L (b : Bool) : Finset (Bool × Y) := univ.image (Prod.mk b)
  have hi (b : Bool) : Function.Injective (Prod.mk b : Y → Bool × Y) :=
    fun _ _ he => congrArg Prod.snd he
  have hn : (L false).Nonempty := univ_nonempty.image _
  have he : (L false).card = (L true).card := by simp [L,card_image_of_injective _ (hi _)]
  have hp (x y) : price d (g x) (g y) = price (views σ) x y := by
    simp [price,total,hd]
  have hv (i) := value_embedding hn he hg (hd i)
  refine ⟨(L false).image g,(L true).image g,hn.image g,by simp [card_image_of_injective _ hg,he],?_⟩
  rw [saving_formula,value_embedding hn he hg hp]
  simp_rw [hv]
  rw [← saving_formula]
  have hh := simple_full h hk
  rwa [side_group,side_group] at hh

theorem full_iff_model (hk : 1 < Fintype.card I) (hf : ∀ i, Pairs (f i)) :
    (∃ p q, Law p ∧ Law q ∧ saving (errors f f) p q = (Fintype.card I : ℝ)-1) ↔
    ∃ (s : Finset X) (_ : s.Nonempty) (σ : Palette I s) (g : Bool × s → X),
      Simple σ ∧ Function.Injective g ∧
        ∀ i x y, errors f f i (g x) (g y) = views σ i x y := by
  constructor
  · rintro ⟨p,q,hp,hq,h⟩
    obtain ⟨x⟩ := inhabited_support hp
    exact ⟨live p,⟨x,x.property⟩,pairs_model hp hq hk hf h⟩
  rintro ⟨s,hs,σ,g,h,hg,hd⟩
  let _ := (show Nonempty s from ⟨⟨hs.choose,hs.choose_spec⟩⟩)
  obtain ⟨a,b,ha,hb,he⟩ := image_full hk h hg hd
  exact ⟨_,_,uniform_law ha,uniform_law (card_pos.mp (hb ▸ card_pos.mpr ha : 0 < b.card)),he⟩

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
