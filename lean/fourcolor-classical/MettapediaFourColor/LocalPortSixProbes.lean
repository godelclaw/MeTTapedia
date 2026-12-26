import MettapediaFourColor.LocalPortSixTypes

/-!
# Four-point balances for the six spokes

Choose four changes of a binary layer around the rim. Use the
corners immediately before those changes as the four test sites.
We use all fifteen masks with four changes and just one test for
the alternating mask. Every row below is one application of the
same reversible component switch.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Six
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}

def cuts : Fin 16 → Probe 6 :=
  ![⟨![true,false,true,false,true,true], 0,1,2,3, 0⟩,
    ⟨![true,false,true,false,false,true], 0,1,2,4, 0⟩,
    ⟨![true,false,true,false,false,false], 0,1,2,5, 0⟩,
    ⟨![true,false,true,true,false,true], 0,1,3,4, 0⟩,
    ⟨![true,false,true,true,false,false], 0,1,3,5, 0⟩,
    ⟨![true,false,true,true,true,false], 0,1,4,5, 0⟩,
    ⟨![true,false,false,true,false,true], 0,2,3,4, 0⟩,
    ⟨![true,false,false,true,false,false], 0,2,3,5, 0⟩,
    ⟨![true,false,false,true,true,false], 0,2,4,5, 0⟩,
    ⟨![true,false,false,false,true,false], 0,3,4,5, 0⟩,
    ⟨![true,true,false,true,false,true], 1,2,3,4, 1⟩,
    ⟨![true,true,false,true,false,false], 1,2,3,5, 1⟩,
    ⟨![true,true,false,true,true,false], 1,2,4,5, 1⟩,
    ⟨![true,true,false,false,true,false], 1,3,4,5, 1⟩,
    ⟨![true,true,true,false,true,false], 2,3,4,5, 2⟩,
    ⟨![true,false,true,false,true,false], 0,1,2,3, 0⟩]

def relation (m : Fin 20 → ℤ) : Fin 16 → ℤ :=
  ![m 9 - m 3,
    m 4 + m 14 - m 0 - m 10,
    m 11 - m 15,
    m 1 - m 17,
    m 4 + m 18 - m 2 - m 16,
    m 19 - m 3,
    m 11 + m 19 - m 5 - m 16,
    m 6 - m 10,
    m 9 + m 18 - m 7 - m 17,
    m 14 - m 15,
    m 18 - m 15,
    m 14 + m 19 - m 13 - m 17,
    m 12 - m 16,
    m 9 + m 11 - m 8 - m 10,
    m 4 - m 3,
    m 0 + m 5 + m 6 + m 7 + m 8 - m 1 - m 2 - m 12 - m 13]

theorem cuts_valid : ∀ i, (cuts i).Valid := by decide +kernel

private theorem normalized :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → ∀ i, pay (cuts i) w = relation (entry w) i := by
  decide +kernel

theorem read (ok : Proper w) (all : Full w) (i : Fin 16) :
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
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) (i : Fin 16) :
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
end FourColor.Augment.Local.Port.Dual.Moment.Six
