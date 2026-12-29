import Mettapedia.Combinatorics.WitnessRigidity.ServiceStrict
import Mettapedia.Combinatorics.WitnessRigidity.ServiceRectangles

/-!
# Minimal bottlenecks of a product are exactly products of minimal bottlenecks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {X' Z' Y' : Type*} [Fintype X'] [Fintype Z'] [Preorder Y']
variable {d' : X' → Y'} {s' : Z' → Y'} {p' q' : ℕ} {a : Finset (X × X')}

theorem Atom.pair (h : Factor d s p q) (h' : Factor d' s' p' q')
    (hq : 0 < q) (hq' : 0 < q') {b : Finset X'}
    (hu : Atom d s p q u) (hb : Atom d' s' p' q' b) :
    Atom (Prod.map d d') (Prod.map s s') (p*p') (q*q') (u ×ˢ b) := by
  refine ⟨hu.1.pair hb.1,hu.2.1.product hb.2.1,?_⟩
  intro t hs ht hn
  obtain ⟨c,e,hc,he,hce⟩ := rectangle_in h h' hq hq' ht hn
  obtain ⟨⟨x,y⟩,hxy⟩ := hc.2.1.product he.2.1
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hx',hy'⟩ := mem_product.mp (hs (hce hxy))
  apply Subset.antisymm hs
  rw [← hc.shared hu h hx hx',← he.shared hb h' hy hy']
  exact hce

theorem atoms_image (h : Factor d s p q) (h' : Factor d' s' p' q')
    (hq : 0 < q) (hq' : 0 < q') :
    atoms (Prod.map d d') (Prod.map s s') (p*p') (q*q') =
      (atoms d s p q ×ˢ atoms d' s' p' q').image (fun x => x.1 ×ˢ x.2) := by
  ext t
  rw [mem_atoms,mem_image]
  constructor
  · intro ht
    obtain ⟨c,e,hc,he,hce⟩ := rectangle_in h h' hq hq' ht.1 ht.2.1
    exact ⟨(c,e),mem_product.mpr ⟨mem_atoms.mpr hc,mem_atoms.mpr he⟩,
      ht.2.2 _ hce (hc.1.pair he.1) (hc.2.1.product he.2.1)⟩
  rintro ⟨⟨c,e⟩,ha,rfl⟩
  obtain ⟨hc,he⟩ := mem_product.mp ha
  exact (mem_atoms.mp hc).pair h h' hq hq' (mem_atoms.mp he)

theorem atom_count (h : Factor d s p q) (h' : Factor d' s' p' q')
    (hq : 0 < q) (hq' : 0 < q') :
    (atoms (Prod.map d d') (Prod.map s s') (p*p') (q*q')).card =
      (atoms d s p q).card * (atoms d' s' p' q').card := by
  rw [atoms_image h h' hq hq',← card_product]
  apply card_image_of_injOn
  rintro ⟨a,b⟩ ha ⟨c,e⟩ hc he
  obtain ⟨h₁,h₂⟩ := mem_product.mp ha
  obtain ⟨h₃,h₄⟩ := mem_product.mp hc
  change a ×ˢ b = c ×ˢ e at he
  apply Prod.ext
  · have := congrArg (Finset.image Prod.fst) he
    rwa [product_image_fst (mem_atoms.mp h₂).2.1,product_image_fst (mem_atoms.mp h₄).2.1] at this
  have := congrArg (Finset.image Prod.snd) he
  rwa [product_image_snd (mem_atoms.mp h₁).2.1,product_image_snd (mem_atoms.mp h₃).2.1] at this

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
