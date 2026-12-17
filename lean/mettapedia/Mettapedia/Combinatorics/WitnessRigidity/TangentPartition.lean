import Mettapedia.Combinatorics.WitnessRigidity.TangentTrue

/-!
# Partitioning the second inputs by their witness midpoint
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Tangent

open Lift

open Twin Palette
variable {I Y Z : Type*} [Fintype I] [AddCommGroup Y] [Module F Y]
  [Fintype Z] [AddCommGroup Z] [Module F Z] {Q : Vec I × Vec I × Z → Y}

omit [Fintype I] [Fintype Z] [Module F Y] in
theorem pair_witness (s : Exact Q) {x u : Vec I} (b : Vec I) (i : Signs (x+u))
    (j : Signs (x-u)) (t : Vec I) :
    ∃ v e, Q ((x,b,v)+(u,t,e)) = 0 ∧ Q ((x,b,v)-(u,t,e)) = 0 := by
  obtain ⟨z,k⟩ := (s (x+u) (b+t)).mpr (signs_valid i _)
  obtain ⟨w,l⟩ := (s (x-u) (b-t)).mpr (signs_valid j _)
  obtain ⟨⟨e,v⟩,h⟩ := (Energy.chord Z).surjective (z,w)
  have f : v+e = z := (Prod.mk.inj h).1
  have g : v-e = w := (Prod.mk.inj h).2
  exact ⟨v,e,by simpa only [Prod.mk_add_mk,f] using k,by simpa only [Prod.mk_sub_mk,g] using l⟩

omit [Module F Y] in
theorem partition (s : Exact Q) (x b : Vec I) [DecidableEq I] :
    ∃ (u : Vec I) (f : Z → Finset (Vec I)), (∑ z, (f z).card) = 3^Fintype.card I ∧
      ∀ z, ∃ w : (f z) → Vec I × Z, Section Q (x,b,z) u w := by
  classical
  obtain ⟨u,i,j⟩ := Clash.endpoints x
  choose v e h using pair_witness s b i j
  let f (z) : Finset (Vec I) := {t | v t = z}
  refine ⟨u,f,?_,?_⟩
  · have g (z) : (f z).card = ∑ t, if v t = z then 1 else 0 := by simp [f]
    simp_rw [g]
    rw [sum_comm]
    simp [Vec,F,ZMod.card]
  · intro z
    have r (t : ↥(f z)) : v t.val = z := (mem_filter.mp t.property).2
    refine ⟨fun t => (t.val,e t.val),Subtype.val_injective,fun t => ?_,fun t => ?_⟩
    · have p := (h t.val).1
      rw [r t] at p
      exact p
    · have p := (h t.val).2
      rw [r t] at p
      exact p

end Tangent
end Mettapedia.Combinatorics.WitnessRigidity
