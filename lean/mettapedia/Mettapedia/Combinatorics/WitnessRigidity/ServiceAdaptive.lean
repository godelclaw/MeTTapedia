import Mettapedia.Combinatorics.WitnessRigidity.ServiceSplice

/-!
# An optimal fixed filter choice against simultaneous adaptive substitutions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset SpliceMasks Isolation
open scoped Classical BigOperators

noncomputable section


variable {X Z C : Type*} {n : ℕ} {R : C → X → Z → Prop} {M : (Fin n → Z) → Fin n → C}

variable {Y : Type*} [Fintype Y] {T : X → Y → Prop} {F : C → Z → Finset Y}

def spliceList (F : C → Z → Finset Y) (M : (Fin n → Z) → Fin n → C) :=
  box (fun z i => F (M z i) (z i))

theorem splice_success (T : X → Y → Prop) (F : C → Z → Finset Y)
    (M : (Fin n → Z) → Fin n → C) :
    successes (joint n T) (spliceList F M) = adaptive (fun c => successes T (F c)) M := by
  funext x z
  exact propext (box_success _ x z)

variable [Fintype C] [Fintype Z] [Nonempty C]

theorem splice_valid (h : ∀ c, partitions (successes T (F c)))
    (hc : Crossed (fun c => successes T (F c))) :
    Valid (joint n T) (spliceList F M) ↔ Separated M := by
  rw [← adaptive_iff h hc,← splice_success]
  constructor
  · intro hv x
    apply hv
    obtain ⟨c⟩ := ‹Nonempty C›
    have hh (i) : ∃ y, T (x i) y := by
      obtain ⟨z,⟨y,hy,_⟩⟩ := (h c (x i)).exists
      exact ⟨y,hy.1⟩
    choose y hy using hh
    exact ⟨y,hy⟩
  exact fun hv x _ => hv x

variable [Fintype X]

theorem fixed_optimum (h : ∀ c, partitions (R c)) (hc : Crossed R)
    (hm : ∀ x, ∃ z, adaptive R M x z) {b : C}
    (hb : ∀ c, Majorizes (loadAt (R c)) (loadAt (R b))) (k : ℚ) (hk : 0 ≤ k) :
    ¬ Better (joint n (R b)) (adaptive R M) k := by
  have hs := ((adaptive_iff h hc).mp hm).resolves
  rw [better_load ((h b).joint n) (adaptive_partitions h hs) hk,load_adaptive,load_joint]
  have hh := hs.lower (u := fun _ c => loadAt (R c)) (v := fun _ => loadAt (R b))
    (fun _ => hb)
  have he : Majorizes (picked M (fun _ c => loadAt (R c))) (weight n (loadAt (R b))) := by
    convert hh using 1
    all_goals rfl
  exact (he.excess_le k).not_gt

theorem filter_optimum (h : ∀ c, partitions (successes T (F c)))
    (hc : Crossed (fun c => successes T (F c))) {b : C}
    (hb : ∀ c, Majorizes (loadAt (successes T (F c))) (loadAt (successes T (F b))))
    (hm : Valid (joint n T) (spliceList F M)) (k : ℚ) (hk : 0 ≤ k) :
    ¬ ListImproves (joint n T) (copies n (F b)) (spliceList F M) k := by
  rw [ListImproves,copies_success,splice_success]
  exact fixed_optimum h hc ((adaptive_iff h hc).mpr ((splice_valid h hc).mp hm)) hb k hk

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
