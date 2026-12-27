import MettapediaFourColor.LocalPortDiamondTransfer

/-!
# The central edge carries twice the sum at the two pentagons
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

def middle : Law 6 := [
    (-2, ⟨![true,false,false,false,true,false], 0,3,4,5,0⟩),
    (4, ⟨![true,false,false,true,false,true], 0,2,3,4,0⟩),
    (14, ⟨![true,false,true,false,false,false], 0,1,2,3,0⟩),
    (-1, ⟨![true,false,true,false,true,false], 0,1,2,3,0⟩),
    (3, ⟨![true,false,true,false,true,false], 0,1,2,5,0⟩),
    (4, ⟨![true,false,true,false,true,false], 0,1,4,5,0⟩),
    (2, ⟨![true,false,true,false,true,false], 0,3,4,5,3⟩),
    (-2, ⟨![true,false,true,false,true,false], 2,3,4,5,2⟩),
    (-2, ⟨![true,false,true,false,true,true], 0,1,2,3,0⟩),
    (4, ⟨![true,true,false,false,true,false], 1,3,4,5,1⟩),
    (-2, ⟨![true,true,false,true,false,false], 0,2,3,4,1⟩),
    (-4, ⟨![true,true,false,true,false,true], 2,3,4,5,1⟩)]

def far : Law 6 := [
    (2, ⟨![true,false,false,false,true,false], 0,3,4,5,0⟩),
    (2, ⟨![true,false,false,true,false,false], 0,2,3,5,0⟩),
    (2, ⟨![true,false,false,true,false,true], 0,2,3,4,0⟩),
    (-2, ⟨![true,false,true,false,true,false], 0,1,2,3,0⟩),
    (1, ⟨![true,false,true,false,true,false], 0,1,2,5,0⟩),
    (3, ⟨![true,false,true,false,true,false], 0,1,4,5,0⟩),
    (2, ⟨![true,false,true,false,true,false], 0,3,4,5,3⟩),
    (-2, ⟨![true,true,false,true,false,false], 0,2,3,4,1⟩)]

theorem valid_middle : Valid middle := by decide +kernel
theorem valid_far : Valid far := by decide +kernel

abbrev Scores (w : Word 6) :=
  weight w middle = 2 * (uniqueAt w 1 - 2 * (uniqueAt w 0 + uniqueAt w 2)) ∧
  weight w far = 2 * (uniqueAt w 4 - (uniqueAt w 0 + uniqueAt w 2))

private theorem named : ∀ i j k l : Ink, let w : Word 6 := ![0,(0,1),i,j,k,l]
    Proper w → Full w → ¬ Trap w → Scores w := by
  decide +kernel

theorem pointwise {w : Word 6} (h : Proper w) (all : Full w) (no : ¬ Trap w) :
    Scores w := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨ok,cov,x,y,e⟩ := fixed_word w h all
  have eq : ![0,(0,1),t 2,t 3,t 4,t 5] = t := by
    funext j
    fin_cases j
    · exact x.symm
    · exact y.symm
    all_goals rfl
  have law := named (t 2) (t 3) (t 4) (t 5)
  dsimp only at law
  rw [eq] at law
  have out : ¬ Trap t := by
    simpa only [Trap,t,Function.comp_apply,(fix_inj _ _).eq_iff] using no
  simpa only [Scores,t,fixed_weight,e] using law ok cov out

variable {W : Type} {H : SimpleGraph W} {z : Fin 6 → W} {S : Finset (W → Ink)}

theorem equations (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z))
    (no : ∀ p ∈ S, ¬ Trap (p ∘ z)) :
    openings S z 1 = 2 * (openings S z 0 + openings S z 2) ∧
    openings S z 4 = openings S z 0 + openings S z 2 := by
  have f (p) (hp : p ∈ S) := pointwise (rim p hp) (all p hp) (no p hp)
  have a := sum_zero disk valid_middle cl
  have b := sum_zero disk valid_far cl
  rw [Finset.sum_congr rfl (fun p hp => (f p hp).1)] at a
  rw [Finset.sum_congr rfl (fun p hp => (f p hp).2)] at b
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at a b
  unfold openings
  omega

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
