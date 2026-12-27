import Mettapedia.Combinatorics.WitnessRigidity.MaskUniqueSample

/-!
# The permutation submatrix is triangular with diagonal one
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
open Finset OrderedBlocks BlockMobius Equiv CycleMask
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

def pairs (p : Parts I) := (univ : Finset (I × I)).filter fun z => related p z.1 z.2

variable {p q : Parts I} {σ : Perm I}

theorem included (a : tours p σ) (e : compatible q σ) : pairs p ⊆ pairs q := by
  rintro ⟨i,j⟩ h
  obtain ⟨b,t,hi,hj⟩ := (mem_filter.mp h).2
  have g : i ∈ cover q := by rw [e.1,a.1]; exact covered.mpr ⟨b,t,hi⟩
  obtain ⟨c,u,v⟩ := covered.mp g
  exact mem_filter.mpr ⟨mem_univ _,c,u,v,inside (a.2 b t) (e.2 c u) hi v hj⟩

theorem recover_block (hp : p ∈ families I) (hq : q ∈ families I) (d : pairs p = pairs q) :
    p ⊆ q := by
  intro b hb
  obtain ⟨i,hi⟩ := (block.mp ((member.mp hp).1 hb)).2.1
  have e (j) : related p i j ↔ related q i j := by
    have g : (i,j) ∈ pairs p ↔ (i,j) ∈ pairs q := by rw [d]
    simpa only [pairs,mem_filter,mem_univ,true_and] using g
  obtain ⟨c,hc,v,_⟩ := (e i).mp ⟨b,hb,hi,hi⟩
  have z : b = c := by
    ext j
    exact ⟨fun u => unique hq hc v ((e j).mp ⟨b,hb,hi,u⟩),
      fun u => unique hp hb hi ((e j).mpr ⟨c,hc,v,u⟩)⟩
  rwa [z]

def entry (p : Parts I) (σ : Perm I) : ℤ := ∏ i, mask p i (σ i)

theorem diagonal (hp : p ∈ families I) (a : tours p σ) : entry p σ = 1 := by
  have g : compatible p σ := ⟨a.1.symm,fun b hb => (a.2 b hb).1⟩
  exact (CycleMask.entry p σ).trans (ite_eq_left ((cycles hp).mpr g))

theorem greater (hp : p ∈ families I) (hq : q ∈ families I)
    (a : tours p σ) (d : q ≠ p) (e : entry q σ ≠ 0) : (pairs p).card < (pairs q).card := by
  have v : passes q σ := by
    by_contra g
    exact e ((CycleMask.entry q σ).trans (ite_eq_right g))
  have sub := included a ((cycles hq).mp v)
  apply card_lt_card
  refine ⟨sub,fun t => d ?_⟩
  have h := Subset.antisymm t sub
  exact Subset.antisymm (recover_block hq hp h) (recover_block hp hq h.symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.MaskUnique
