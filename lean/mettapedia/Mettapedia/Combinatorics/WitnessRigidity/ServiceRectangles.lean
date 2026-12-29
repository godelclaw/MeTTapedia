import Mettapedia.Combinatorics.WitnessRigidity.ServiceAtoms
import Mettapedia.Combinatorics.WitnessRigidity.ServiceTwoSteps

/-!
# Every nonempty tight set in a product contains a rectangle of atoms
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {X' Z' Y' : Type*} [Fintype X'] [Fintype Z'] [Preorder Y']
variable {d' : X' → Y'} {s' : Z' → Y'} {p' q' : ℕ} {a : Finset (X × X')}

theorem Atom.inside (hu : Atom d s p q u) (hv : Tight d s p q v) (h : Factor d s p q)
    {x : X} (hx : x ∈ u) (hy : x ∈ v) : u ⊆ v := by
  have he := hu.2.2 _ inter_subset_left (hu.1.meet hv h) ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  exact he ▸ (inter_subset_right (s₁ := u) (s₂ := v))

omit [Fintype X] [Fintype X'] in
theorem Tight.pair {b : Finset X'} (hu : Tight d s p q u) (hb : Tight d' s' p' q' b) :
    Tight (Prod.map d d') (Prod.map s s') (p*p') (q*q') (u ×ˢ b) := by
  have he : access (Prod.map d d') (Prod.map s s') (u ×ˢ b) =
      access d s u ×ˢ access d' s' b := by
    ext ⟨z,w⟩
    rw [pair_mem]
    simp only [mem_product,mem_access]
    grind
  unfold Tight at *
  rw [he,card_product,card_product,mul_mul_mul_comm,hu,hb,mul_mul_mul_comm]

theorem rectangle_in (h : Factor d s p q) (h' : Factor d' s' p' q')
    (hq : 0 < q) (hq' : 0 < q')
    (ht : Tight (Prod.map d d') (Prod.map s s') (p*p') (q*q') a) (hn : a.Nonempty) :
    ∃ r b, Atom d s p q r ∧ Atom d' s' p' q' b ∧ r ×ˢ b ⊆ a := by
  obtain ⟨hl,hr⟩ := (tensor_iff h h' hq hq').mp ht
  obtain ⟨⟨x,y⟩,hxy⟩ := hn
  obtain ⟨r,hry,ha⟩ := (hl y).atom ⟨x,mem_fiber.mpr hxy⟩
  obtain ⟨i,hi⟩ := ha.2.1
  obtain ⟨b,hbi,hb⟩ := (hr i).atom ⟨y,mem_fiber.mpr (mem_flip.mpr (mem_fiber.mp (hry hi)))⟩
  refine ⟨r,b,ha,hb,?_⟩
  rintro ⟨x',y'⟩ he
  obtain ⟨hx',hy'⟩ := mem_product.mp he
  have hi' : i ∈ fiber a y' := mem_fiber.mpr (mem_flip.mp (mem_fiber.mp (hbi hy')))
  exact mem_fiber.mp (ha.inside (hl y') h hi hi' hx')

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
