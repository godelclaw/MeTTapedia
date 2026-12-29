import MettapediaFourColor.LocalPortPackHeptagon

/-!
# A basis of signed cuts on 7 positions
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

namespace Heptagon

def cuts : Fin 48 → Probe 7 := ![
  ⟨![true,true,true,true,false,true,false], 0,4,5,6,6⟩,
  ⟨![true,false,true,false,false,false,true], 1,2,3,6,0⟩,
  ⟨![true,true,true,false,true,true,false], 0,3,4,6,6⟩,
  ⟨![true,false,true,true,true,true,false], 0,1,2,6,6⟩,
  ⟨![true,true,true,false,true,false,true], 3,4,5,6,2⟩,
  ⟨![true,false,true,true,true,false,true], 1,2,5,6,0⟩,
  ⟨![true,false,true,true,false,true,true], 1,2,4,5,0⟩,
  ⟨![true,false,true,false,true,true,true], 1,2,3,4,0⟩,
  ⟨![true,true,false,true,true,true,false], 0,2,3,6,6⟩,
  ⟨![true,false,false,true,false,false,true], 1,3,4,6,0⟩,
  ⟨![true,true,false,true,true,false,true], 2,3,5,6,1⟩,
  ⟨![true,true,false,true,false,false,true], 2,3,4,6,1⟩,
  ⟨![true,true,false,true,false,false,false], 0,2,3,4,6⟩,
  ⟨![true,true,false,true,false,true,true], 2,3,4,5,1⟩,
  ⟨![true,false,false,false,true,false,true], 1,4,5,6,0⟩,
  ⟨![true,true,false,false,true,false,true], 2,4,5,6,1⟩,
  ⟨![true,true,false,false,true,false,false], 0,2,4,5,6⟩,
  ⟨![true,true,false,false,false,true,false], 0,2,5,6,6⟩,
  ⟨![true,false,true,false,false,true,true], 1,2,3,5,0⟩,
  ⟨![true,false,true,true,true,false,false], 0,1,2,5,6⟩,
  ⟨![true,true,true,false,true,false,false], 0,3,4,5,6⟩,
  ⟨![true,false,true,true,false,false,false], 0,1,2,4,6⟩,
  ⟨![true,false,true,true,false,false,true], 1,2,4,6,0⟩,
  ⟨![true,true,true,false,false,true,false], 0,3,5,6,6⟩,
  ⟨![true,false,false,true,false,true,true], 1,3,4,5,0⟩,
  ⟨![true,true,false,true,true,false,false], 0,2,3,5,6⟩,
  ⟨![true,false,false,true,true,true,false], 0,1,3,6,6⟩,
  ⟨![true,false,false,true,true,false,false], 0,1,3,5,6⟩,
  ⟨![true,false,false,true,true,false,true], 1,3,5,6,0⟩,
  ⟨![true,false,false,false,true,true,false], 0,1,4,6,6⟩,
  ⟨![true,false,true,false,true,false,false], 0,1,2,3,0⟩,
  ⟨![true,false,true,false,true,false,false], 0,1,2,5,6⟩,
  ⟨![true,false,true,false,true,false,false], 0,3,4,5,6⟩,
  ⟨![true,false,true,false,true,false,false], 1,2,3,4,1⟩,
  ⟨![true,false,true,false,true,false,false], 2,3,4,5,2⟩,
  ⟨![true,false,true,false,false,true,false], 0,1,2,3,0⟩,
  ⟨![true,false,true,false,false,true,false], 0,1,2,6,6⟩,
  ⟨![true,false,true,false,false,true,false], 0,3,5,6,6⟩,
  ⟨![true,false,true,false,false,true,false], 1,2,3,5,1⟩,
  ⟨![true,false,false,true,false,true,false], 0,1,3,4,0⟩,
  ⟨![true,false,false,true,false,true,false], 0,4,5,6,6⟩,
  ⟨![true,false,false,true,false,true,false], 1,3,4,5,2⟩,
  ⟨![true,false,true,false,true,false,true], 1,2,3,4,1⟩,
  ⟨![true,false,true,false,true,false,true], 1,2,3,6,0⟩,
  ⟨![true,false,true,false,true,false,true], 1,4,5,6,0⟩,
  ⟨![true,true,false,true,false,true,false], 0,2,3,4,1⟩,
  ⟨![true,true,false,true,false,true,false], 0,2,3,6,6⟩,
  ⟨![true,false,true,false,true,true,false], 0,1,2,3,0⟩]

theorem cuts_valid : ∀ i, (cuts i).Valid := by decide +kernel

def rows (v : Fin 55 → ℤ) : Fin 48 → ℤ := ![
  v 2 - v 1,
  v 10 - v 2,
  v 9 - v 5,
  v 24 - v 6,
  v 7 - v 11,
  v 8 - v 27,
  v 29 - v 14,
  v 15 - v 53,
  v 35 - v 20,
  v 25 - v 21,
  v 22 - v 37,
  v 33 - v 26,
  v 27 - v 34,
  v 40 - v 28,
  v 36 - v 35,
  v 47 - v 45,
  v 46 - v 48,
  v 53 - v 54,
  v 1 + v 50 - v 9 - v 41,
  v 5 + v 26 - v 7 - v 25,
  v 6 + v 12 - v 8 - v 10,
  v 11 + v 32 - v 17 - v 22,
  v 16 + v 23 - v 12 - v 31,
  v 14 + v 17 - v 15 - v 16,
  v 20 + v 54 - v 24 - v 51,
  v 21 + v 38 - v 23 - v 36,
  v 28 + v 48 - v 29 - v 47,
  v 31 + v 45 - v 33 - v 43,
  v 34 + v 44 - v 32 - v 46,
  v 37 + v 41 - v 38 - v 40,
  v 2 + v 3 + v 44 + v 47 - v 16 - v 18 - v 35 - v 37,
  v 2 + v 16 + v 37 + v 47 - v 3 - v 18 - v 35 - v 44,
  v 3 + v 16 + v 35 + v 47 - v 2 - v 18 - v 37 - v 44,
  v 16 + v 18 + v 44 + v 47 - v 2 - v 3 - v 35 - v 37,
  v 3 + v 16 + v 37 + v 44 - v 2 - v 18 - v 35 - v 47,
  v 3 + v 4 + v 49 + v 51 - v 11 - v 12 - v 40 - v 42,
  v 3 + v 11 + v 42 + v 51 - v 4 - v 12 - v 40 - v 49,
  v 4 + v 11 + v 40 + v 51 - v 3 - v 12 - v 42 - v 49,
  v 11 + v 12 + v 49 + v 51 - v 3 - v 4 - v 40 - v 42,
  v 22 + v 23 + v 52 + v 53 - v 26 - v 27 - v 49 - v 50,
  v 23 + v 26 + v 49 + v 53 - v 22 - v 27 - v 50 - v 52,
  v 26 + v 27 + v 52 + v 53 - v 22 - v 23 - v 49 - v 50,
  v 0 + v 17 + v 19 + v 43 + v 48 - v 4 - v 5 - v 6 - v 38,
  v 5 + v 6 + v 17 + v 19 + v 38 - v 0 - v 4 - v 43 - v 48,
  v 0 + v 6 + v 17 + v 38 + v 48 - v 4 - v 5 - v 19 - v 43,
  v 24 + v 25 + v 41 + v 42 - v 29 - v 30 - v 31 - v 32 - v 39,
  v 29 + v 31 + v 39 + v 42 - v 24 - v 25 - v 30 - v 32 - v 41,
  v 0 + v 1 + v 45 + v 46 + v 52 + v 54 - v 7 - v 8 - v 13 - v 14 - v 36 - v 39]

def point (w : Word 7) (i : Fin 55) : ℤ := if tag w = i then 1 else 0

private theorem arithmetic : ∀ a2 a3 a4 a5 a6 : Ink, let w : Word 7 := ![0,(0,1),a2,a3,a4,a5,a6]
    Admissible w → ∀ i, pay (cuts i) w = rows (point w) i := by
  decide +kernel

theorem signs {w : Word 7} (ok : Admissible w) (i : Fin 48) :
    pay (cuts i) w = rows (point w) i := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨q,same⟩ := normalize ok
  have e := arithmetic (t 2) (t 3) (t 4) (t 5) (t 6)
  dsimp only at e
  rw [same] at e
  have eq := e q i
  have et : point t = point w := by
    funext j
    rw [point,point,name_change _ _ ⟨fix_inj _ _,fix_surj _ _⟩]
  rw [fixed_pay,et] at eq
  exact eq

set_option maxHeartbeats 1200000 in
-- Distribute the finite field sum over 48 signed equations.
theorem relation {W : Type} {H : SimpleGraph W} {S : Finset (W → Ink)} {z : Fin 7 → W}
    (disk : Divides H z) (cl : Closed H S) (ok : ∀ p ∈ S, Admissible (p ∘ z)) (i : Fin 48) :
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

end Heptagon

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
