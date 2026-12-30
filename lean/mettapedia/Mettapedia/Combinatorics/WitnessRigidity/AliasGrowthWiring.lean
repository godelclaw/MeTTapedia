import Mettapedia.Combinatorics.WitnessRigidity.AliasGrowthBlock

/-!
# Duplicating precisely the message bits of the graph predicate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
open Finset CrossRead ResidualMemory ProbeProjection Replication
open scoped Classical

noncomputable section

variable {I R L : Type*} [Fintype I] [Fintype L]
variable {u : R → Row I} {V : Finset R} {r : R}
variable {S : Finset (Test (R × (I ⊕ L)))}

def wire (I R L : Type*) : Wiring (I ⊕ (R × L)) (R × (I ⊕ L)) where
  tap z := some (Sum.map id (fun l => (z.1,l)) z.2)
  mask _ := false

variable [Fintype R]

theorem projected (u : R → Row I) (L : Type*) :
    project (wire I R L) (verify u L univ) = graph (copies u L) := by
  funext x
  apply propext
  constructor
  · intro h
    funext z
    obtain ⟨r,l⟩ := z
    simpa [answer,input,copies,Wiring.bit,wire,Function.comp_def] using h r (mem_univ _) l
  · intro h r _ l
    simpa [answer,input,copies,Wiring.bit,wire,Function.comp_def] using congrFun h (r,l)

theorem exact_aliases (I L : Type*) [Fintype I] [Fintype L] (hr : 2 ≤ Fintype.card R) :
    (aliases (wire I R L) univ).card = Fintype.card I := by
  obtain ⟨a,b,hn⟩ := Fintype.one_lt_card_iff_nontrivial.mp hr |>.exists_pair_ne
  have he : aliases (wire I R L) univ =
      (univ : Finset I).image (Sum.inl : I → I ⊕ R × L) := by
    ext z
    cases z with
    | inl i =>
      refine iff_of_true ?_ (mem_image_of_mem _ (mem_univ i))
      exact mem_aliases.mpr ⟨(a,.inl i),mem_univ _,(b,.inl i),mem_univ _,
        fun h => hn (congrArg Prod.fst h),rfl,rfl⟩
    | inr j =>
      suffices h : Sum.inr j ∉ aliases (wire I R L) univ by simp [h]
      intro h
      obtain ⟨⟨a,_|_⟩,_,⟨b,_|_⟩,_,hne,h₁,h₂⟩ := mem_aliases.mp h <;>
        simp [wire] at h₁ h₂
      grind
  rw [he,card_image_of_injective _ Sum.inl_injective,card_univ]

end

end Mettapedia.Combinatorics.WitnessRigidity.AliasGrowth
