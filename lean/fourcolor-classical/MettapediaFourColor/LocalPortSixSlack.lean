import MettapediaFourColor.LocalPortSixRectangle

/-!
# Opening counts recover the support of the six-spoke exchanges

Each of the six corners is unique in seven of the twenty words.
Together with the class distribution this gives the exact cost in
opening counts of losing one of the three rectangles.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Six
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {S : Finset (W → Ink)}


def loads (m : Fin 20 → ℤ) : Fin 6 → ℤ :=
  ![m 5 + m 6 + m 10 + m 11 + m 13 + m 14 + m 15,
    m 1 + m 3 + m 5 + m 8 + m 9 + m 17 + m 19,
    m 7 + m 8 + m 11 + m 12 + m 15 + m 16 + m 18,
    m 2 + m 3 + m 4 + m 6 + m 7 + m 9 + m 10,
    m 0 + m 1 + m 2 + m 14 + m 15 + m 17 + m 18,
    m 0 + m 3 + m 4 + m 12 + m 13 + m 16 + m 19]

private theorem slots :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → ∀ i, uniqueAt w i = loads (entry w) i := by
  decide +kernel

theorem linear (ok : Proper w) (all : Full w) (i : Fin 6) :
    uniqueAt w i = loads (entry w) i := by
  refine reduce (fun v => uniqueAt v i = loads (entry v) i) ?_ ?_ ok all
  · intro x y v ih
    rw [show entry (fix x y ∘ v) = entry v from funext (fixed_entry x y)] at ih
    simpa only [uniqueAt,Function.comp_apply,(fix_inj x y).eq_iff] using ih
  exact fun x y z t a b => slots x y z t a b i

theorem read_openings (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    openings S z = loads (frequency S z) := by
  funext i
  rw [openings,Finset.sum_congr rfl (fun p h => linear (rim p h) (all p h) i)]
  fin_cases i <;> simp [loads,frequency,Finset.sum_add_distrib]

def values (a b c d e : ℤ) : Fin 6 → ℤ :=
  ![3*(b+c+e),3*(a+b+d),3*(a+c+e),3*(b+c+d),3*(a+b+e),3*(a+c+d)]

theorem load_eq (a b c d e : ℤ) :
    loads (counts a b c d e) = values a b c d e := by
  funext i
  fin_cases i <;> simp [loads,counts,values] <;> omega

theorem exact_slack (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    3 * (openings S z 0 + openings S z 1) - 2 * (openings S z 2 + openings S z 5) =
      21 * frequency S z 2 := by
  obtain ⟨a,b,c,d,e,_,_,_,_,_,sum,_,eq⟩ := distribution disk cl rim all
  rw [read_openings rim all,eq,load_eq]
  simp [values,counts]
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Six
