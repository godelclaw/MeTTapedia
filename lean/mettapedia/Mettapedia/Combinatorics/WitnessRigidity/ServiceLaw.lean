import Mettapedia.Combinatorics.WitnessRigidity.ServiceClosure

/-!
# The tight-set preorder and the number of repairs under independent choice
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset FiniteCoupling
open scoped Classical BigOperators

noncomputable section


variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Preorder Y]
variable {d : X → Y} {s : Z → Y} {p q : ℕ} {u v : Finset X}
variable {X' Z' Y' : Type*} [Fintype X'] [Fintype Z'] [Preorder Y']
variable {d' : X' → Y'} {s' : Z' → Y'} {p' q' : ℕ} {a : Finset (X × X')}

theorem forced_pair (h : Factor d s p q) (h' : Factor d' s' p' q')
    (hq : 0 < q) (hq' : 0 < q') (x : X) (y : X') :
    forced (Prod.map d d') (Prod.map s s') (p*p') (q*q') (x,y) =
      forced d s p q x ×ˢ forced d' s' p' q' y := by
  ext ⟨i,j⟩
  rw [mem_forced,mem_product]
  constructor
  · rintro ⟨⟨a,ht,hxy⟩,hf⟩
    obtain ⟨hl,hr⟩ := (tensor_iff h h' hq hq').mp ht
    have hx := ((hl y).forces (mem_fiber.mpr hxy)).1
    have hy := ((hr x).forces (mem_fiber.mpr (mem_flip.mpr hxy))).1
    exact mem_product.mp (hf _ ((tight_forced h x).pair (tight_forced h' y))
      (mem_product.mpr ⟨hx,hy⟩))
  rintro ⟨hi,hj⟩
  obtain ⟨⟨r,hr,hx⟩,hi⟩ := mem_forced.mp hi
  obtain ⟨⟨b,hb,hy⟩,hj⟩ := mem_forced.mp hj
  refine ⟨⟨r ×ˢ b,hr.pair hb,mem_product.mpr ⟨hx,hy⟩⟩,?_⟩
  intro t ht hxy
  obtain ⟨hl,hr'⟩ := (tensor_iff h h' hq hq').mp ht
  have he := mem_fiber.mp (hi _ (hl y) (mem_fiber.mpr hxy))
  exact mem_flip.mp (mem_fiber.mp (hj _ (hr' i) (mem_fiber.mpr (mem_flip.mpr he))))

/-- The baseline exception is tested on the product itself. One factor
may already have the smallest ratio allowed by its two cardinalities. -/
theorem strict_product (h : ExactFactor d s p q) (h' : ExactFactor d' s' p' q')
    (hp : 0 < p) (hp' : 0 < p') (k : ℕ) :
    (∃ E, Improves (Prod.map d d') (Prod.map s s') (p*p') (q*q') E ∧ E.card ≤ k) ↔
      Fintype.card (X × X')*(q*q') < Fintype.card (Z × Z')*(p*p') ∧
        (atoms d s p q).card * (atoms d' s' p' q').card ≤ k := by
  rw [strict_iff (h.product h') (Nat.mul_pos hp hp'),atom_count h.2.1 h'.2.1 h.1 h'.1]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
