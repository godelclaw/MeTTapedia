import Mettapedia.Combinatorics.WitnessRigidity.LabelBasis

/-!
# Restricting the simultaneous choice to a smaller witness cube
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

variable {H Y L K : Type*}

def pad (e : H ↪ Y) : Bits H ↪ Bits Y where
  toFun x := Function.extend e x (fun _ => false)
  inj' := by
    intro x z hx
    funext i
    have := congrFun hx (e i)
    simpa only [e.injective.extend_apply] using this

@[simp] theorem pad_at (e : H ↪ Y) (x : Bits H) (i : H) :
    pad e x (e i) = x i := e.injective.extend_apply x (fun _ => false) i

variable [AddCommGroup L]

def inflate (e : H ↪ Y) (w : Seed H L) : Seed Y L :=
  (w.1,Function.extend e w.2 (fun _ => 0))

variable [Fintype H] [Fintype Y]

theorem agree (e : H ↪ Y) (w : Seed H L) (x : Bits H) :
    label (inflate e w) (pad e x) = label w x := by
  let f (i : Y) := if pad e x i then (inflate e w).2 i else 0
  have he (i : H) : f (e i) = if x i then w.2 i else 0 := by
    simp [f,inflate,e.injective.extend_apply]
  have hz (y : Y) (_ : y ∈ univ) (hy : y ∉ univ.image e) : f y = 0 := by
    have hn : ¬∃ i, e i = y := by simpa using hy
    simp [f,inflate,Function.extend_apply' _ _ _ hn]
  have hs := sum_subset (subset_univ (univ.image e)) hz
  rw [sum_image e.injective.injOn] at hs
  simp_rw [he] at hs
  exact congrArg (w.1 + ·) hs.symm

variable [Fintype K] [Fintype L]

/-- Every deletion has the extra coordinates zero. It suffices to realize
each required label on this subcube. The labeling may also occur elsewhere. -/
theorem smaller (e : H ↪ Y) (hq : 2 ≤ Fintype.card L)
    (hr : 2 * (Fintype.card K * Fintype.card L * (Fintype.card L - 1)) ≤ 2^Fintype.card H) :
    ∃ (d : Fin (count (Fintype.card K) (2^Fintype.card H)) → Bits Y)
      (w : Fin (count (Fintype.card K) (2^Fintype.card H)) → Seed Y L),
      Universal K d (fun i => label (w i)) := by
  have hc : Fintype.card (Bits H) = 2^Fintype.card H := by simp [Bits]
  rw [← hc] at hr ⊢
  obtain ⟨B,hB⟩ := precommit (regular (I := H) (L := L)) (by omega) hr
  let d (i : Fin (count (Fintype.card K) (Fintype.card (Bits H)))) := (B i).2
  let g (i : Fin (count (Fintype.card K) (Fintype.card (Bits H)))) := label (B i).1
  refine ⟨pad e ∘ d,fun i => inflate e (B i).1,?_⟩
  apply (rename_iff (d := d) (g := g) (pad e) _ (fun i j => agree e (B i).1 (d j))).mpr
  exact hB

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
