import MettapediaFourColor.LocalPortPackHexagon

/-!
# A basis of signed cuts on 6 positions
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Hexagon

def cuts : Fin 16 → Probe 6 := ![
  ⟨![true,true,true,false,true,false], 0,3,4,5,2⟩,
  ⟨![true,false,true,true,true,false], 0,1,2,5,0⟩,
  ⟨![true,false,true,false,true,true], 1,2,3,4,1⟩,
  ⟨![true,false,true,true,false,true], 1,2,4,5,1⟩,
  ⟨![true,true,false,true,true,false], 0,2,3,5,1⟩,
  ⟨![true,true,false,true,false,true], 2,3,4,5,2⟩,
  ⟨![true,false,true,false,false,false], 0,1,2,3,0⟩,
  ⟨![true,false,false,false,true,false], 0,1,4,5,0⟩,
  ⟨![true,false,false,true,false,false], 0,1,3,4,0⟩,
  ⟨![true,false,true,false,false,true], 1,2,3,5,1⟩,
  ⟨![true,false,true,true,false,false], 0,1,2,4,0⟩,
  ⟨![true,false,false,true,false,true], 1,3,4,5,2⟩,
  ⟨![true,true,false,true,false,false], 0,2,3,4,1⟩,
  ⟨![true,false,false,true,true,false], 0,1,3,5,0⟩,
  ⟨![true,true,false,false,true,false], 0,2,4,5,1⟩,
  ⟨![true,false,true,false,true,false], 0,1,2,3,0⟩]

theorem cuts_valid : ∀ i, (cuts i).Valid := by decide +kernel

def rows (v : Fin 20 → ℤ) : Fin 16 → ℤ := ![
  v 2 - v 1,
  v 6 - v 1,
  v 14 - v 1,
  v 4 - v 8,
  v 9 - v 5,
  v 7 - v 11,
  v 17 - v 11,
  v 12 - v 11,
  v 18 - v 16,
  v 2 + v 12 - v 0 - v 16,
  v 2 + v 7 - v 3 - v 5,
  v 6 + v 17 - v 5 - v 19,
  v 6 + v 12 - v 8 - v 10,
  v 7 + v 14 - v 8 - v 13,
  v 14 + v 17 - v 15 - v 16,
  v 0 + v 13 + v 15 + v 18 + v 19 - v 3 - v 4 - v 9 - v 10]

def point (w : Word 6) (i : Fin 20) : ℤ := if tag w = i then 1 else 0

private theorem arithmetic : ∀ a2 a3 a4 a5 : Ink, let w : Word 6 := ![0,(0,1),a2,a3,a4,a5]
    Admissible w → ∀ i, pay (cuts i) w = rows (point w) i := by
  decide +kernel

theorem signs {w : Word 6} (ok : Admissible w) (i : Fin 16) :
    pay (cuts i) w = rows (point w) i := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨q,same⟩ := normalize ok
  have e := arithmetic (t 2) (t 3) (t 4) (t 5)
  dsimp only at e
  rw [same] at e
  have eq := e q i
  have et : point t = point w := by
    funext j
    rw [point,point,name_change _ _ ⟨fix_inj _ _,fix_surj _ _⟩]
  rw [fixed_pay,et] at eq
  exact eq

theorem relation {W : Type} {H : SimpleGraph W} {S : Finset (W → Ink)} {z : Fin 6 → W}
    (disk : Divides H z) (cl : Closed H S) (ok : ∀ p ∈ S, Admissible (p ∘ z)) (i : Fin 16) :
    rows (byTag S z tag) i = 0 := by
  have v : Valid [(1,cuts i)] := by
    intro t ht
    rw [List.mem_singleton] at ht
    rw [ht]
    exact cuts_valid i
  have eq := sum_zero disk v cl
  simp only [weight,one_mul,add_zero] at eq
  rw [Finset.sum_congr rfl fun p hp => signs (ok p hp) i] at eq
  fin_cases i <;>
    simpa [rows,Finset.sum_sub_distrib,Finset.sum_add_distrib,byTag,point] using eq

end Hexagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
