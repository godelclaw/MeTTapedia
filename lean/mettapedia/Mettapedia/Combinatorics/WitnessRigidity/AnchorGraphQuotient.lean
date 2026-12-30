import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphPlane
import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphHalving

/-!
# Pull back palettes of translated independent sets through a change of coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {I L Y K : Type*} [Fintype L] {R : Y → Y → Prop}

def Adjacent (B : Bits I → Prop) (u v : Bits I) :=
  u = v ∨ B (add u v)

def translates (D : L → Bits I) (y : Bits I) :=
  univ.image (fun i => add (D i) y)

theorem translated {D : L → Bits I} {B : Bits I → Prop}
    (hi : Function.Injective D) (hs : ∀ i j, ¬ B (add (D i) (D j))) :
    Multiple (Adjacent B) (Fintype.card L) (translates D) := by
  constructor
  · intro y
    have hu : Function.Injective (fun i => add (D i) y) := (add_cancel y).comp hi
    rw [translates,card_image_of_injective _ hu,card_univ]
  intro y z hr t hy hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  obtain ⟨j,_,he⟩ := mem_image.mp hz
  have ha : add y z = add (D i) (D j) := by
    funext a
    have hh := congrFun he a
    unfold add at hh ⊢
    revert hh
    generalize y a = u
    generalize z a = v
    generalize D i a = b
    generalize D j a = c
    revert u v b c
    decide
  exact hr.resolve_right (fun h => hs i j (ha ▸ h))

def Respects (R : Y → Y → Prop) (T : K → K → Prop) (g : Y → K) :=
  ∀ y z, R y z → y ≠ z → T (g y) (g z) ∧ g y ≠ g z

theorem Respects.lift {g : Y → K} {T : K → K → Prop} (h : Respects R T g)
    (ht : ∀ z, T z z) {A C : Type*} {f : (A → K) → C} (hf : Proper (Power A T) f) :
    Proper (Power A R) (fun u => f (g ∘ u)) := by
  intro u v hr he
  have hp : Power A T (g ∘ u) (g ∘ v) := by
    intro i
    by_cases hh : u i = v i
    · simp [Function.comp,hh,ht]
    exact (h _ _ (hr i) hh).1
  have hh := hf _ _ hp he
  exact funext (fun i => by_contra fun hn => (h _ _ (hr i) hn).2 (congrFun hh i))

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
