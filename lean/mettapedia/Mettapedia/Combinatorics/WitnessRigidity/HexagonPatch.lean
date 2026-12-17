import Mettapedia.Combinatorics.WitnessRigidity.HexagonBlocks

/-!
# A binary correction works for every pair of sites
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Hexagon

open Lift

open Routing
variable {I G : Type*} (e : I ≃ G × Cell) [DecidableEq I] [DecidableEq G]

theorem restrict_single (i : I) (a : F) (g : G) : part e (Pi.single i a) g =
    if g = (e i).1 then Pi.single (e i).2 a else 0 := by
  funext j
  by_cases eq : g = (e i).1 <;>
    simp [part,Pi.single_apply,Equiv.symm_apply_eq,eq,Prod.ext_iff]

def patch (i j : I) (a b : F) : F :=
  if (e i).1 = (e j).1 then cross (e i).2 (e j).2 a b else 0

def unitCode (i : I) (a : F) : Pack G := (0,write e (Pi.single i a))

def correction (G : Type*) : Pack G := (1,0)

theorem one {a : F} (b : Bit a) (i : I) :
    check e (Pi.single i a) (unitCode e i a) = 0 := by
  apply (check_eq ..).mpr
  refine ⟨.inl rfl,rfl,fun g => ?_⟩
  rw [restrict_single]
  split
  · exact singleton_accepts _ _ b
  exact blank_accepts (.inl rfl)

omit [DecidableEq I] in
theorem patch_bit {a b : F} (ha : Bit a) (hb : Bit b) (i j : I) : Bit (patch e i j a b) := by
  unfold patch
  split
  · exact cross_bit _ _ ha hb
  exact .inl rfl

theorem two {a b : F} (ha : Bit a) (hb : Bit b) {i j : I} (ne : i ≠ j) :
    check e (Pi.single i a + Pi.single j b)
      (unitCode e i a + unitCode e j b + patch e i j a b • correction G) = 0 := by
  apply (check_eq ..).mpr
  simp only [unitCode,correction,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_one,zero_add,smul_zero,add_zero,write_add,true_and]
  refine ⟨patch_bit _ ha hb _ _,fun g => ?_⟩
  change Accepts _ (part e (Pi.single i a) g + part e (Pi.single j b) g)
  rw [restrict_single,restrict_single]
  by_cases q : (e i).1 = (e j).1
  · have distinct : (e i).2 ≠ (e j).2 := fun eq => ne (e.injective (Prod.ext q eq))
    rw [patch,ite_eq_left q,q]
    split
    · exact pair_accepts _ _ distinct ha hb
    rw [add_zero]
    exact blank_accepts (cross_bit _ _ ha hb)
  rw [patch,ite_eq_right q]
  by_cases u : g = (e i).1
  · rw [ite_eq_left u,ite_eq_right (u ▸ q),add_zero]
    exact singleton_accepts _ _ ha
  rw [ite_eq_right u,zero_add]
  split
  · exact singleton_accepts _ _ hb
  exact blank_accepts (.inl rfl)

end Hexagon
end Mettapedia.Combinatorics.WitnessRigidity
