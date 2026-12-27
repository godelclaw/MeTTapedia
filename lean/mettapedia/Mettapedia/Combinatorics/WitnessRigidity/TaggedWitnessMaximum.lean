import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessPins

/-!
# Optimizing over a prescribed ordered set of prices
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I : Type*} {R : W → X → Prop} {tag : X → I}
variable {t : Finset W} {pin : I → W → W}

noncomputable def best (P : Type*) [Preorder P] (R : W → X → Prop) (t : Finset W) :=
  Nat.findGreatest (fun n => ∃ p : W → P, width R (fixed p) t = n) t.card

theorem le_best {P : Type*} [Preorder P] (R : W → X → Prop) (t : Finset W)
    (p : W → P) : width R (fixed p) t ≤ best P R t := by
  apply Nat.le_findGreatest (P := fun n => ∃ q : W → P, width R (fixed q) t = n)
  · exact width_le_iff.mpr fun _ sub _ => card_le_card sub
  exact ⟨p,rfl⟩

theorem achieved (P : Type*) [Preorder P] [Nonempty P] (R : W → X → Prop) (t : Finset W) :
    ∃ p : W → P, width R (fixed p) t = best P R t := by
  let p := fun _ : W => Classical.arbitrary P
  have le : width R (fixed p) t ≤ t.card :=
    width_le_iff.mpr fun _ sub _ => card_le_card sub
  exact Nat.findGreatest_spec (P := fun n => ∃ q : W → P, width R (fixed q) t = n)
    le ⟨p,rfl⟩

theorem best_iff {P : Type*} [Preorder P] [Nonempty P] {n : ℕ} :
    n ≤ best P R t ↔ ∃ p : W → P, n ≤ width R (fixed p) t := by
  obtain ⟨p,hp⟩ := achieved P R t
  exact ⟨fun le => ⟨p,hp.symm ▸ le⟩,fun ⟨q,h⟩ => h.trans (le_best _ _ q)⟩

theorem levels {k n : ℕ} [NeZero k] :
    n ≤ best (Fin k) R t ↔ Blocks R t n k := best_iff.trans blocks_iff.symm

theorem ordered {n : ℕ} : n ≤ best ℕ R t ↔ Triangular R t n :=
  best_iff.trans triangular_iff.symm

theorem best_upper [Fintype I] (P : Type*) [Preorder P] [Nonempty P]
    (R : W → X → Prop) (t : Finset W) (tag : X → I) :
    best P R t ≤ ∑ i, best P (slice R tag i) t := by
  obtain ⟨p,h⟩ := achieved P R t
  rw [← h]
  exact (upper R (fixed p) t tag).trans (sum_le_sum fun _ _ => le_best _ _ p)

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
