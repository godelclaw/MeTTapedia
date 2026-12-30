import MettapediaFourColor.LocalPortDuplexFibre

/-!
# Counting a named six-ring word by its orbit
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Duplex
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore RimWord Port.Dual.Moment
variable {W : Type} {G H : SimpleGraph W} {x y i j : W} {p q r : W → Ink}
  {a b c d e f t : Ink} {z : Fin 6 → W} {S : Finset (W → Ink)}
  {w : Word 6}

def pool (S : Finset (W → Ink)) (z : Fin 6 → W) (k : ℕ) :=
  S.filter (fun p => Six.signature (p ∘ z) = k)

theorem measured (m : Profile S z 768) (j : Fin 18) :
    ((pool S z (Chamber.signatures j)).card : ℤ) = Chamber.counts 0 768 j := by
  rw [← m.scale]
  simp [pool,Chamber.frequency,Chamber.entry]

theorem tags_size : Fintype.card Tags = 384 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_perm,show Fintype.card Ink = 4 by decide]
  rfl

def bundle (S : Finset (W → Ink)) (x y : W) (z : Fin 6 → W) (w : Word 6) (u : Tags) :=
  fibre S x y z (u.1 ∘ w) u.2.1 u.2.2

variable [Finite W]

theorem orbit (h : PairPatch G x y z) (cl : Moment.Closed (away2 G x y) S)
    (w : Word 6) (a b : Ink) :
    (Finset.univ.sigma (bundle S x y z w)).card = 384 * (fibre S x y z w a b).card := by
  rw [Finset.card_sigma]
  simp only [bundle,← sizes h cl w a b,Finset.sum_const,Finset.card_univ,tags_size,smul_eq_mul]

theorem upper (h : PairPatch G x y z) (cl : Moment.Closed (away2 G x y) S)
    (a b : Ink) (k : ℕ) (same : ∀ u : Equiv.Perm Ink, Six.signature (u ∘ w) = k)
    (inj : ∀ u v : Equiv.Perm Ink, u ∘ w = v ∘ w → u = v) :
    384 * (fibre S x y z w a b).card ≤ (pool S z k).card := by
  rw [← orbit h cl]
  apply Finset.card_le_card_of_injOn (fun s => s.2)
  · intro j hj
    obtain ⟨hp,_,_,e⟩ := at_fibre.mp (Finset.mem_sigma.mp hj).2
    exact Finset.mem_filter.mpr ⟨hp,by rw [e]; apply same⟩
  rintro ⟨⟨u,i,t⟩,p⟩ hp ⟨⟨v,j,r⟩,q⟩ hq e
  change p = q at e
  subst q
  obtain ⟨_,i₁,t₁,f₁⟩ := at_fibre.mp (Finset.mem_sigma.mp hp).2
  obtain ⟨_,i₂,t₂,f₂⟩ := at_fibre.mp (Finset.mem_sigma.mp hq).2
  have b : u = v := inj _ _ (f₁.symm.trans f₂)
  rw [b,show i = j from i₁.symm.trans i₂,show t = r from t₁.symm.trans t₂]

theorem lower (h : PairPatch G x y z) (cl : Moment.Closed (away2 G x y) S)
    (a b : Ink) (k : ℕ)
    (all : ∀ p ∈ S, Six.signature (p ∘ z) = k → ∃ u : Equiv.Perm Ink, p ∘ z = u ∘ w) :
    (pool S z k).card ≤ 384 * (fibre S x y z w a b).card := by
  rw [← orbit h cl]
  apply le_trans _ (Finset.card_image_le (f := fun s => s.2))
  apply Finset.card_le_card
  intro p hp
  obtain ⟨j,o⟩ := Finset.mem_filter.mp hp
  obtain ⟨u,m⟩ := all p j o
  exact Finset.mem_image.mpr ⟨⟨(u,p x,p y),p⟩,
    Finset.mem_sigma.mpr ⟨Finset.mem_univ _,at_fibre.mpr ⟨j,rfl,rfl,m⟩⟩,rfl⟩

end
end FourColor.Augment.Local.Port.Vertex.Tally.Duplex
