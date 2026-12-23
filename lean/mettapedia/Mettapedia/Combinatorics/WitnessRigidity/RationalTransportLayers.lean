import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportWitness
import Mettapedia.Combinatorics.WitnessRigidity.RationalTransportMaximum

/-!
# The geometric examples force both orientations into every complete suite
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
open Finset
open scoped Classical
open JointTest TreeTransport UniformTransport

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
open ForestTransport LayerTransport

theorem saving_gain (d : I → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    gain (price d) d p q = saving d p q := by simp [gain,saving,gap,price]

theorem layer_pinned (n : ℕ) (b : Bool) : Pinned (Fin 3) (pop n b) (pop n (!b)) := by
  obtain ⟨r,s,hr,hs,hu,_,hk,_,hl⟩ :=
    improve (pop_law n b) (pop_law n (!b)) (price (tariff n)) (tariff n)
  rw [saving_gain,saving_gain,pop_full] at hl
  have hh : saving (tariff n) r s ≤ 2 := by
    have hm := ForestTransport.maximum (d := tariff n) hr hs (fun i => unit_miss _ _)
    norm_num at hm
    exact hm
  obtain ⟨c,rfl,rfl⟩ := (only hr hs).mp (le_antisymm hh hl)
  have he : c = b := by
    by_contra hn
    have hz : pop n b (0,c,0) = 0 := by simp [pop,ramp,hn]
    exact (pop_pos (n := n) (b := c) (x := (0,c,0))).mpr rfl |>.ne' (hu _ hz)
  rwa [← he]

theorem mandatory (n : ℕ) (T : (World n → ℝ) → (World n → ℝ) → Prop)
    (ht : Complete (Fin 3) T) (b : Bool) : T (pop n b) (pop n (!b)) :=
  (complete_iff T).mp ht _ _ (pop_law n b) (pop_law n (!b)) (layer_pinned n b)

theorem exponential (n M : ℕ)
    (ht : Complete (Fin 3) (Empirical (X := World n) (Y := World n) M)) :
    LayerTransport.denom n ≤ M := by
  obtain ⟨m,hm,hk,h,_⟩ := mandatory n _ ht false
  exact (Nat.le_of_dvd hm ((LayerTransport.precision false).mp h)).trans hk

end Mettapedia.Combinatorics.WitnessRigidity.RationalTransport
