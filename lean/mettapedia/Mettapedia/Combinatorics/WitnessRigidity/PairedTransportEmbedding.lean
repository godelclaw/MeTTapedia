import Mettapedia.Combinatorics.WitnessRigidity.PairedTransportLower

/-!
# Relabeling a uniform test inside a larger space
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
open Finset JointTest TreeTransport UniformTransport ForestTransport
open scoped Classical


variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

theorem map_cost {s t : Finset X} (hs : s.Nonempty) (hst : s.card = t.card)
    (f : X → Y) (hs' : (s.image f).card = s.card) (ht' : (t.image f).card = t.card)
    {c : X → X → ℝ} {d : Y → Y → ℝ} (hd : ∀ x ∈ s, ∀ y ∈ t, d (f x) (f y) = c x y) :
    value (uniform (s.image f)) (uniform (t.image f)) d ≤ value (uniform s) (uniform t) c := by
  obtain ⟨a,ha,hr,hc,he⟩ := assignment hs hst c
  have lab (g : X × X → X) (v : Finset X) (hv : a.image g = v)
      (hsz : (a.image g).card = a.card) (hfv : (v.image f).card = v.card) :
      tally (fun z : a => f (g z.val)) = mark (v.image f) := by
    have hu : a.image (f ∘ g) = v.image f := by rw [← hv,image_image]
    have hi : Set.InjOn (f ∘ g) a :=
      card_image_iff.mp (by rw [hu,hfv,← hv,hsz])
    rw [tally_inj (fun z : a => f (g z.val)) (fun x y h => Subtype.ext (hi x.property y.property h)),← hu]
    congr 1
    ext z; simp [Function.comp_def]
  have hj := tally_joint (fun z : a => f z.val.1) (fun z : a => f z.val.2)
  rw [lab Prod.fst s hr ha.1 hs',lab Prod.snd t hc ha.2 ht'] at hj
  have hk := scale hj (a := (s.card : ℝ)⁻¹) (by positivity)
  have he₁ : (s.card : ℝ)⁻¹ • mark (s.image f) = uniform (s.image f) := by rw [uniform,hs']
  have he₂ : (s.card : ℝ)⁻¹ • mark (t.image f) = uniform (t.image f) := by rw [uniform,ht',hst]
  rw [he₁,he₂] at hk
  have ht := card_pos.mp (hst ▸ card_pos.mpr hs : 0 < t.card)
  have hu := value_le (uniform_law (hs.image f)) (uniform_law (ht.image f)) hk d
  rw [cost_scale,tally_cost] at hu
  have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  apply le_of_mul_le_mul_left _ hn
  rw [he,cost_mark,← sum_attach a (fun z => c z.1 z.2)]
  apply ((le_inv_mul_iff₀ hn).mp hu).trans
  apply le_of_eq
  exact sum_congr rfl fun z _ => hd z.val.1 (hr ▸ mem_image_of_mem Prod.fst z.property)
    z.val.2 (hc ▸ mem_image_of_mem Prod.snd z.property)

theorem value_embedding {s t : Finset X} (hs : s.Nonempty) (hst : s.card = t.card)
    {f : X → Y} (hf : Function.Injective f) {c : X → X → ℝ} {d : Y → Y → ℝ}
    (hd : ∀ x y, d (f x) (f y) = c x y) :
    value (uniform (s.image f)) (uniform (t.image f)) d = value (uniform s) (uniform t) c := by
  let _ : Nonempty X := ⟨Classical.choose hs⟩
  let g := Function.invFun f
  have hg (x) : g (f x) = x := Function.leftInverse_invFun hf x
  have hei (u : Finset X) : (u.image f).image g = u := by simp [image_image,Function.comp_def,hg]
  have he (u : Finset X) : ((u.image f).image g).card = (u.image f).card := by
    rw [hei,card_image_of_injective _ hf]
  have ht : (s.image f).card = (t.image f).card := by simp [card_image_of_injective _ hf,hst]
  apply le_antisymm (map_cost hs hst f (card_image_of_injective _ hf)
    (card_image_of_injective _ hf) (fun x _ y _ => hd x y))
  have hh := map_cost (hs.image f) ht g (he s) (he t) (c := d) (d := c) (by
    intro x hx y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    rw [hg,hg,hd])
  rwa [hei,hei] at hh


theorem Witness.embed {d : I → X → X → ℝ} {e : I → Y → Y → ℝ} {r : ℕ}
    (h : Witness d r) {f : X → Y} (hf : Function.Injective f)
    (he : ∀ i x y, e i (f x) (f y) = d i x y) : Witness e r := by
  obtain ⟨s,t,hs,ht,hb,hl⟩ := h
  have hp (x y) : price e (f x) (f y) = price d x y := by
    simp [price,total,he]
  have hi (i) := value_embedding hs ht hf (he i)
  refine ⟨s.image f,t.image f,hs.image _,by simp [card_image_of_injective _ hf,ht],
    by simpa [card_image_of_injective _ hf] using hb,?_⟩
  rw [saving_formula,value_embedding hs ht hf hp]
  simp_rw [hi]
  rwa [saving_formula] at hl

end Mettapedia.Combinatorics.WitnessRigidity.PairedTransport
