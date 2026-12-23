import MettapediaFourColor.LocalPortMomentSum

/-!
# Opening counts on pentagons and hexagons

If the outside uses all four colours, deleting a single spoke permits
exactly one extension when its colour is unique on the rim, and none
otherwise. The counts agree around a pentagon. On a hexagon the three
alternating differences across diameters agree.

The pentagon equality is related to the constancy of Kászonyi numbers
on a pentagon. See Bradley, arXiv:1302.2655, Theorem 4.5. Here we
use boundary colourings on a disk.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {H : SimpleGraph W} {p : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {w : Word k}

def uniqueAt (w : Word k) (i : Fin k) : ℤ :=
  if ∀ j, w j = w i → j = i then 1 else 0

def five : Law 5 := [
    (-1, ⟨![true,false,true,false,true], 1,2,3,4, 0⟩),
    (1, ⟨![true,true,false,true,false], 0,2,3,4, 1⟩),
    (-1, ⟨![true,false,false,true,false], 0,1,3,4, 0⟩)]

def six : Law 6 := [
    (-3, ⟨![true,false,true,false,true,false], 0,1,2,3, 0⟩),
    (3, ⟨![true,false,true,false,true,false], 0,1,2,5, 0⟩),
    (5, ⟨![true,false,true,false,true,false], 0,1,4,5, 0⟩),
    (3, ⟨![true,false,true,false,true,false], 0,3,4,5, 3⟩),
    (-5, ⟨![true,false,true,false,true,false], 1,2,3,4, 1⟩),
    (-3, ⟨![true,false,true,false,true,false], 2,3,4,5, 2⟩),
    (4, ⟨![true,true,false,true,false,false], 0,2,3,4, 1⟩),
    (-4, ⟨![true,false,false,true,true,false], 0,1,3,5, 0⟩)]

theorem five_valid : Valid five := by decide +kernel
theorem six_valid : Valid six := by decide +kernel

abbrev Full (w : Word k) := ∀ c : Ink, ∃ i, w i = c

private theorem five_words :
    ∀ x y z : Ink, let w : Word 5 := ![0,(0,1),x,y,z]
    Proper w → Full w → weight w five = uniqueAt w 0 - uniqueAt w 1 := by
  decide +kernel

private theorem six_words :
    ∀ x y z t : Ink, let w : Word 6 := ![0,(0,1),x,y,z,t]
    Proper w → Full w → weight w six =
      4 * (uniqueAt w 0 - uniqueAt w 3 - uniqueAt w 2 + uniqueAt w 5) := by
  decide +kernel

theorem fixed_word (w : Word k) (h : Proper w) (all : Full w) :
    let f := fix (w 0) (w 1)
    Proper (f ∘ w) ∧ Full (f ∘ w) ∧ (f ∘ w) 0 = 0 ∧ (f ∘ w) 1 = (0,1) ∧
      ∀ i, uniqueAt (f ∘ w) i = uniqueAt w i := by
  refine ⟨fun i e => h i (fix_inj _ _ e),?_,fix_first _ _,fix_next (by simpa using h 0),?_⟩
  · intro c
    obtain ⟨t,rfl⟩ := fix_surj (w 0) (w 1) c
    obtain ⟨i,rfl⟩ := all t
    exact ⟨i,rfl⟩
  intro i
  simp only [uniqueAt,Function.comp_apply,(fix_inj _ _).eq_iff]

theorem five_eq {w : Word 5} (h : Proper w) (all : Full w) :
    weight w five = uniqueAt w 0 - uniqueAt w 1 := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨ok,cov,x,y,e⟩ := fixed_word w h all
  have eq : ![0,(0,1),t 2,t 3,t 4] = t := by
    funext j
    fin_cases j
    · exact x.symm
    · exact y.symm
    all_goals rfl
  have law := five_words (t 2) (t 3) (t 4)
  dsimp only at law
  rw [eq] at law
  simpa only [t,fixed_weight,e] using law ok cov

theorem six_eq {w : Word 6} (h : Proper w) (all : Full w) :
    weight w six = 4 * (uniqueAt w 0 - uniqueAt w 3 - uniqueAt w 2 + uniqueAt w 5) := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨ok,cov,x,y,e⟩ := fixed_word w h all
  have eq : ![0,(0,1),t 2,t 3,t 4,t 5] = t := by
    funext j
    fin_cases j
    · exact x.symm
    · exact y.symm
    all_goals rfl
  have law := six_words (t 2) (t 3) (t 4) (t 5)
  dsimp only at law
  rw [eq] at law
  simpa only [t,fixed_weight,e] using law ok cov

def openings (S : Finset (W → Ink)) (z : Fin k → W) (i : Fin k) : ℤ :=
  ∑ p ∈ S, uniqueAt (p ∘ z) i

variable {S : Finset (W → Ink)}

theorem pentagon {z : Fin 5 → W} (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    openings S z 0 = openings S z 1 := by
  have h := sum_zero disk five_valid cl
  rw [Finset.sum_congr rfl (fun p hp => five_eq (rim p hp) (all p hp)),
    Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

theorem hexagon {z : Fin 6 → W} (disk : Divides H z) (cl : Closed H S)
    (rim : ∀ p ∈ S, Proper (p ∘ z)) (all : ∀ p ∈ S, Full (p ∘ z)) :
    openings S z 0 - openings S z 3 = openings S z 2 - openings S z 5 := by
  have h := sum_zero disk six_valid cl
  rw [Finset.sum_congr rfl (fun p hp => six_eq (rim p hp) (all p hp)),← Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib] at h
  unfold openings
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment
