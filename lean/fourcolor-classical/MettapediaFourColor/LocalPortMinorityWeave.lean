import MettapediaFourColor.LocalPortMinorityBundle
import MettapediaFourColor.LocalPortTen

/-!
# Independent interiors after retaining the four seam values
-/
namespace FourColor.Augment.Local.Port.Dual.Minority
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Fifths
open Board

def weave (k : Id) (u v : Word 5) : Rim := fun i =>
  let j := (i - start k).val
  if lt : j < 5 then u ⟨j,lt⟩ else v ⟨j-5,by omega⟩

theorem left_at (k i : Id) (u v : Word 5) :
    weave k u v (site k 0 i) = u i := by
  simp [weave,site,start]

theorem right_at (k i : Id) (u v : Word 5) :
    weave k u v (site k 5 i) = v i := by
  have e : (site k 5 i - start k).val = i.val + 5 :=
    (show ∀ k i, (site k 5 i - start k).val = i.val + 5 by decide) k i
  simp [weave,e]

theorem paths (k : Id) (u v : Word 5) (a : Ten.valid u) (b : Ten.valid v)
    (lc : u 4 ≠ v 0) (rc : v 4 ≠ u 0) : Pairing k (weave k u v) := by
  have panel {w : Word 5} (h : Ten.valid w) : w 0 ≠ w 4 ∧ ∀ c, ∃ i, w i = c :=
    ⟨(h.1 4).symm,h.2⟩
  refine ⟨?_,by simpa only [Panel,left_at] using panel a,
    by simpa only [Panel,right_at] using panel b⟩
  have sides : ∀ k i,
      (∃ j : Id, j ≠ 4 ∧ i = site k 0 j ∧ i+1 = site k 0 (j+1)) ∨
      (∃ j : Id, j ≠ 4 ∧ i = site k 5 j ∧ i+1 = site k 5 (j+1)) ∨
      (i = site k 0 4 ∧ i+1 = site k 5 0) ∨ (i = site k 5 4 ∧ i+1 = site k 0 0) :=
    by decide +kernel
  intro i
  rcases sides k i with ⟨j,_,f,g⟩|⟨j,_,f,g⟩|⟨f,g⟩|⟨f,g⟩
  · rw [g,f,left_at,left_at]; exact a.1 _
  · rw [g,f,right_at,right_at]; exact b.1 _
  · rw [g,f,left_at,right_at]; exact lc
  rw [g,f,right_at,left_at]; exact rc

theorem ends (k : Id) (w : Rim) :
    Aligned (k-1) w ↔ w (site k 0 4) = w (site k 5 4) := by
  have ind : ∀ k, (start (k-1) = site k 0 4 ∧ start (k-1)+5 = site k 5 4) ∨
      (start (k-1) = site k 5 4 ∧ start (k-1)+5 = site k 0 4) := by decide
  unfold Aligned
  rcases ind k with ⟨f,g⟩|⟨f,g⟩
  · rw [g,f]
  rw [g,f,eq_comm]

def Compatible (t : Mode) (a b c d : Ink) :=
  b ≠ c ∧ d ≠ a ∧ (if t = 0 then a ≠ c else if t = 1 then b ≠ d else a = c)

theorem usable (k : Id) {t : Mode} (u v : Word 5) (a : Ten.valid u) (b : Ten.valid v)
    (fit : Compatible t (u 0) (u 4) (v 0) (v 4)) : Fits t k (weave k u v) := by
  refine ⟨paths k u v a b fit.1 fit.2.1,?_⟩
  have first_site (w : Rim) : Aligned k w ↔ w (site k 0 0) = w (site k 5 0) := by
    simp [site,start,Aligned]
  simpa only [Gate,ends k,first_site,left_at,right_at] using fit.2.2


end Fifths

end
end FourColor.Augment.Local.Port.Dual.Minority
