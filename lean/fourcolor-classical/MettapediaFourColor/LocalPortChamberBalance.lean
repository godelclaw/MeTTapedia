import MettapediaFourColor.LocalPortChamberTypes

/-!
# The same sixteen switch identities at an adjacent pair

The four-point tests see the cyclic order of the exterior only.
Changing the interior changes the columns of their linear system.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Six (signature PairAt cuts cuts_valid fixed_pair)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

def relation (m : Fin 18 → ℤ) : Fin 16 → ℤ :=
  ![m 12 - m 7,
    m 3 + m 10 - m 0 - m 14,
    m 15 - m 2,
    m 5 - m 2,
    m 3 - m 4,
    m 1 - m 6,
    m 15 - m 17,
    m 5 + m 16 - m 6 - m 14,
    m 12 - m 11,
    m 10 - m 7,
    m 8 - m 6,
    m 10 - m 9,
    m 5 - m 7,
    m 12 + m 15 - m 13 - m 14,
    m 3 - m 2,
    m 0 + m 11 + m 13 + m 16 + m 17 - m 1 - m 4 - m 8 - m 9]

private theorem normalized :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → ¬ Fill w → ∀ i, pay (cuts i) w = relation (entry w) i := by
  decide +kernel

theorem read (ok : Proper w) (all : ¬ Fill w) (i : Fin 16) :
    pay (cuts i) w = relation (entry w) i := by
  refine reduce (fun v => pay (cuts i) v = relation (entry v) i) ?_ ?_ ok all
  · intro x y v h
    have e : entry (fix x y ∘ v) = entry v := funext (fixed_entry _ _)
    rwa [fixed_pay,e] at h
  · exact fun x y z t a b => normalized x y z t a b i

theorem sum_relation (S : Finset (W → Ink)) (z : Fin 6 → W) (i : Fin 16) :
    (∑ p ∈ S, relation (entry (p ∘ z)) i) = relation (frequency S z) i := by
  fin_cases i <;> simp [relation,frequency,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem balance (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, ¬ Fill (p ∘ z)) (i : Fin 16) :
    relation (frequency S z) i = 0 := by
  have law : Valid [(1,cuts i)] := by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact cuts_valid i
  have h := sum_zero disk law cl
  simp only [weight,one_mul,add_zero] at h
  rwa [Finset.sum_congr rfl (fun p hp => read (rim p hp) (all p hp) i),
    sum_relation] at h

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber
