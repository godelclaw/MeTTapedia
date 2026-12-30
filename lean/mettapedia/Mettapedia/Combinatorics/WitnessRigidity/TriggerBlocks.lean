import Mettapedia.Combinatorics.WitnessRigidity.TriggerThreshold

/-!
# A free block of coordinates for every alternative
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Trigger
open Finset CrossRead Isolation FiberLift SkipLaw ProbeProjection FiberReserve FiberCorner SkipProgram Replication PrefixFormula PrefixFormula.Scale ProbeProjection.Rows SkipHosts
open scoped Classical

noncomputable section

variable {E X Z I : Type} {r : ℕ} {a : Setting E r}
variable {c : Site E r ⊕ X ≃ Z} {T : I → Finset E} {G : I → I → Prop}

def liftWord (c : Site E r ⊕ X ≃ Z) (y : Word E r) (u : Bits X) : Bits Z :=
  Sum.elim y u ∘ c.symm

def readCore (c : Site E r ⊕ X ≃ Z) (w : Bits Z) : Word E r :=
  fun i => w (c (.inl i))

theorem lift_inj (c : Site E r ⊕ X ≃ Z) (y : Word E r) :
    Function.Injective (liftWord c y) := by
  intro u v h
  funext i
  simpa [liftWord] using congrFun h (c (.inr i))

@[simp] theorem read_lift (c : Site E r ⊕ X ≃ Z) (y : Word E r) (u : Bits X) :
    readCore c (liftWord c y u) = y := by
  funext i
  simp [liftWord,readCore]

def blocks [Fintype X] (c : Site E r ⊕ X ≃ Z) (y : Word E r) :=
  univ.image (liftWord c y)

theorem blocks_size [Fintype X] (c : Site E r ⊕ X ≃ Z) (y : Word E r) :
    (blocks c y).card = 2^Fintype.card X := by
  rw [blocks,card_image_of_injective _ (lift_inj _ _)]
  simp [Bits]

def alternatives (c : Site E r ⊕ X ≃ Z) (T : I → Finset E)
    (a : Setting E r) (z : Bits Z) (x : Bits I) (w : Bits Z) :=
  w = z ∨ ((∃ i, Calls T a i (readCore c w)) ∧ ∀ i, Calls T a i (readCore c w) → x i = true)

theorem expanded [Fintype X] (ht : Represents T (Legal G)) (c : Site E r ⊕ X ≃ Z)
    (a : Setting E r) (z : Bits Z) :
    Rich G T (blocks c) a z (alternatives c T a z) := by
  refine ⟨fun _ => .inl rfl,?_,?_⟩
  · intro x hx w
    refine or_iff_left ?_
    rintro ⟨⟨i,j,hj,h⟩,hp⟩
    apply (ht x).mp hx
    exact ⟨j.1,⟨i,(mem_product.mp hj).1⟩,fun u hu => hp _ ⟨j,mem_product.mpr ⟨hu,mem_univ _⟩,h⟩⟩
  intro x e he y hs w hw
  obtain ⟨u,_,rfl⟩ := mem_image.mp hw
  right
  rw [read_lift]
  exact (hs.answers he).resolve_left hs.ne

theorem call_core (T : I → Finset E) (a : Setting E r) (c : Site E r ⊕ X ≃ Z)
    (i : I) (ht : (T i).card ≤ 100) :
    Test (1+100*r*2) (fun w => Calls T a i (readCore c w)) := by
  have hh (j : Site E r) : Test 1 (fun w => Hit a (readCore c w) j) := by
    by_cases h : a j = some true
    · exact ⟨Form.atom (c (.inl j)),le_rfl,fun _ => by simp [Hit,h,Form.eval,readCore]⟩
    exact ⟨Form.bit false,le_rfl,fun _ => by simp [Hit,h,Form.eval]⟩
  obtain ⟨f,hf,he⟩ := any_test (P := fun j w => Hit a (readCore c w) j) (n := 1)
    ((T i) ×ˢ (univ : Finset (Fin r))) (fun j _ => hh j)
  rw [card_product,card_univ,Fintype.card_fin] at hf
  exact ⟨f,hf.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)) _),he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Trigger
