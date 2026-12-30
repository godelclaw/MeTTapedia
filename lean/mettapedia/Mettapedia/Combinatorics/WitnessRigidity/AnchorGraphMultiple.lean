import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphPower

/-!
# Rounding multiple colors after independent repetition
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y A K : Type*} {R : Y → Y → Prop} {a b k r : ℕ} {S : Y → Finset K}

/-- Each vertex has at least a colors. Distinct adjacent vertices have
disjoint palettes. -/
def Multiple (R : Y → Y → Prop) (a : ℕ) (S : Y → Finset K) :=
  (∀ y, a ≤ (S y).card) ∧
  ∀ y z, R y z → ∀ i, i ∈ S y → i ∈ S z → y = z

def palettes [Fintype A] (S : Y → Finset K) (y : A → Y) : Finset (A → K) :=
  Fintype.piFinset (fun i => S (y i))

theorem Multiple.power (h : Multiple R a S) (A : Type*) [Fintype A] :
    Multiple (Power A R) (a ^ Fintype.card A) (palettes S) := by
  constructor
  · intro y
    rw [palettes,Fintype.card_piFinset]
    have he := prod_le_prod' (s := univ) (f := fun _ => a)
      (g := fun i => (S (y i)).card) (fun i _ => h.1 (y i))
    simpa using he
  intro y z hr g hy hz
  exact funext fun i => h.2 _ _ (hr i) (g i)
    (Fintype.mem_piFinset.mp hy i) (Fintype.mem_piFinset.mp hz i)

variable [Fintype Y] [Fintype K]

theorem Multiple.round (h : Multiple R a S)
    (hb : Fintype.card Y * (Fintype.card K - a)^k < Fintype.card K ^ k) :
    ∃ f : Y → Fin k, Proper R f := by
  let bad (y : Y) := Fintype.piFinset (fun _ : Fin k => univ \ S y)
  have he (y) (_ : y ∈ univ) : (bad y).card ≤ (Fintype.card K - a)^k := by
    simp only [bad,Fintype.card_piFinset,card_sdiff_of_subset (subset_univ _),
      prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (h.1 _) _) _
  have hh : (univ.biUnion bad).card < (univ : Finset (Fin k → K)).card := by
    apply card_biUnion_le.trans_lt
    apply (sum_le_sum he).trans_lt
    simpa using hb
  obtain ⟨g,_,hg⟩ := exists_mem_notMem_of_card_lt_card hh
  have hc : ∀ y, ∃ i, g i ∈ S y := by
    intro y
    by_contra! hn
    exact hg (mem_biUnion.mpr ⟨y,mem_univ _,Fintype.mem_piFinset.mpr
      fun i => mem_sdiff.mpr ⟨mem_univ _,hn i⟩⟩)
  choose f hf using hc
  exact ⟨f,fun y z hr hh' => h.2 _ _ hr _ (hf y) (hh'.symm ▸ hf z)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
