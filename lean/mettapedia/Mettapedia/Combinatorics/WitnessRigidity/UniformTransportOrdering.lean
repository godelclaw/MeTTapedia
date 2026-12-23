import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportEmpirical

/-!
# Reading the two matchings as a permutation of the first matching
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


variable {X Y : Type*}

theorem order_by {Z : Type*} (f : X → Z) (s t : Finset X)
    (hs : Set.InjOn f s) (ht : Set.InjOn f t) (he : s.image f = t.image f) :
    ∃ e : s ≃ t, ∀ z : s, f (e z) = f z := by
  let g (z : s) : s.image f := ⟨f z,mem_image_of_mem _ z.property⟩
  let h (z : t) : s.image f := ⟨f z,he.symm ▸ mem_image_of_mem _ z.property⟩
  have hg : Function.Bijective g := by
    refine ⟨fun z w hz => Subtype.ext (hs z.property w.property (congrArg Subtype.val hz)),?_⟩
    rintro ⟨a,ha⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨⟨x,hx⟩,rfl⟩
  have hh : Function.Bijective h := by
    refine ⟨fun z w hz => Subtype.ext (ht z.property w.property (congrArg Subtype.val hz)),?_⟩
    rintro ⟨a,ha⟩
    rw [he] at ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨⟨x,hx⟩,rfl⟩
  let e := Equiv.ofBijective g hg
  let u := Equiv.ofBijective h hh
  exact ⟨e.trans u.symm,fun z => congrArg Subtype.val (u.apply_symm_apply (e z))⟩

theorem Block.ordering (B : Block X Y) :
    ∃ σ : Equiv.Perm B.a, ∀ e : X → Y → ℝ,
      (∑ z : B.a, e (σ z).val.1 z.val.2) = ∑ z ∈ B.b, e z.1 z.2 := by
  obtain ⟨g,hg⟩ := order_by Prod.snd B.a B.b (card_image_iff.mp B.left.2)
    (card_image_iff.mp B.right.2) B.col
  obtain ⟨f,hf⟩ := order_by Prod.fst B.b B.a (card_image_iff.mp B.right.1)
    (card_image_iff.mp B.left.1) B.row.symm
  refine ⟨g.trans f,fun e => ?_⟩
  rw [← sum_attach B.b (fun z => e z.1 z.2)]
  have he := g.sum_comp (fun z : B.b => e z.val.1 z.val.2)
  apply Eq.trans _ he
  exact sum_congr rfl fun z _ => by rw [Equiv.trans_apply,hf,hg]

theorem tally_on {Z : Type*} (B : Block X Y) (f : X × Y → Z) (hf : Set.InjOn f B.a) :
    tally (fun z : B.a => f z) = mark (B.a.image f) := by
  rw [tally_inj (fun z : B.a => f z.val) (fun x y h => Subtype.ext (hf x.property y.property h))]
  congr 1
  ext z
  simp

theorem Block.tallies (B : Block X Y) :
    tally (fun z : B.a => z.val.1) = mark (rows B.a) ∧
    tally (fun z : B.a => z.val.2) = mark (cols B.a) := by
  exact ⟨tally_on B Prod.fst (card_image_iff.mp B.left.1),tally_on B Prod.snd (card_image_iff.mp B.left.2)⟩


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
