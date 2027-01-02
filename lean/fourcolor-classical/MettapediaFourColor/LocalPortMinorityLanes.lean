import MettapediaFourColor.LocalPortMinorityProduct

/-!
# Moving both conflicts to a prescribed pair

Keep a seam mode but release its colours. Place a single zero in
each pentagon. Only the two cross edges and the extra equality or
inequality at the seam can forbid a pair of sites.
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

abbrev Permit (t : Mode) (i j : Id) :=
  ¬ (i = 4 ∧ j = 0) ∧ ¬ (i = 0 ∧ j = 4) ∧
  (if t = 0 then ¬ (i = 0 ∧ j = 0)
   else if t = 1 then ¬ (i = 4 ∧ j = 4) else (i = 0 ↔ j = 0))

abbrev Outline (a b : Ink) (i : Id) := a ≠ b ∧ (a = 0 ↔ i = 0) ∧ (b = 0 ↔ i = 4)
abbrev Pin (w : Word 5) (i : Id) := ∀ j, w j = 0 ↔ j = i

theorem outline : ∀ t i j, Permit t i j → ∃ a b c d : Ink,
    Compatible t a b c d ∧ Outline a b i ∧ Outline c d j := by
  unfold Compatible
  decide +kernel

theorem single_zero (a b : Ink) (i : Id) (ok : Outline a b i) :
    ∃ w, Ten.valid w ∧ Pin w i ∧ w 0 = a ∧ w 4 = b := by
  have fill : ∀ a b i, Outline a b i → ∃ x y z : Ink,
      Ten.valid ![a,x,y,z,b] ∧ Pin ![a,x,y,z,b] i := by
    unfold Ten.valid Function.Surjective
    decide +kernel
  obtain ⟨x,y,z,good,pos⟩ := fill a b i ok
  exact ⟨_,good,pos,rfl,rfl⟩

abbrev PairAt (w : Rim) (x y : Fin 10) := ∀ j, w j = 0 ↔ j = x ∨ j = y

theorem separated : ∀ k i j, site k 0 i ≠ site k 5 j := by decide
theorem onto_sites : ∀ k h, (∃ i, h = site k 0 i) ∨ ∃ j, h = site k 5 j := by decide

theorem place (k : Id) {i j : Id} {t : Mode} (ok : Permit t i j) :
    ∃ w, Fits t k w ∧ PairAt w (site k 0 i) (site k 5 j) := by
  obtain ⟨a,b,c,d,fit,lo,hi⟩ := outline t i j ok
  obtain ⟨u,vu,l,lu,ru⟩ := single_zero a b i lo
  obtain ⟨v,vv,r,lv,rv⟩ := single_zero c d j hi
  refine ⟨_,usable k u v vu vv (by rwa [lu,ru,lv,rv]),fun h => ?_⟩
  have inj : ∀ k d i j, site k d i = site k d j ↔ i = j := by decide +kernel
  rcases onto_sites k h with ⟨x,rfl⟩|⟨x,rfl⟩
  · rw [left_at,l,inj,or_iff_left (separated _ _ _)]
  rw [right_at,r,inj,or_iff_right (separated _ _ _).symm]

theorem across (k : Id) (t : Mode) (w : Rim) (h : Fits t k w) (i j : Id)
    (p : PairAt w (site k 0 i) (site k 5 j)) : Permit t i j := by
  have seam := match_seam h
  have inj : ∀ k d i j, site k d i = site k d j ↔ i = j := by decide +kernel
  have a (x : Id) := (p (site k 0 x)).trans
    ((or_iff_left (separated _ _ _)).trans (inj _ _ _ _))
  have b (x : Id) := (p (site k 5 x)).trans
    ((or_iff_right (separated _ _ _).symm).trans (inj _ _ _ _))
  have forbid {x y : Id} (h : w (site k 0 x) ≠ w (site k 5 y)) :
      ¬ (i = x ∧ j = y) :=
    fun e => h (((a x).mpr e.1.symm).trans ((b y).mpr e.2.symm).symm)
  refine ⟨forbid seam.1,forbid seam.2.1.symm,?_⟩
  have g := seam.2.2
  fin_cases t
  · exact forbid g
  · exact forbid g
  change w (site k 0 0) = w (site k 5 0) at g
  change i = 0 ↔ j = 0
  rw [eq_comm,← a, g,b,eq_comm]

end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
