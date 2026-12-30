import MettapediaFourColor.LocalPortTriadGram
import MettapediaFourColor.LocalPortTriadFive

/-!
# Alternating edge values around two adjacent pentagons
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
namespace Gram
variable {W : Type} {G : SimpleGraph W} {x y u v l : W} {z : Fin 5 → W}
  {p : W → Ink} {P Q : Fin 5 → W → Ink} {t : Fin 5}

structure Arm (G : SimpleGraph W) (x y : W) (a : W → Trit) : Prop where
  zero : a y = 0
  nz : ∀ ⦃i⦄, G.Adj x i → i ≠ y → a i ≠ 0
  path : ∀ ⦃i j⦄, G.Adj x i → G.Adj i j → G.Adj j x → i ≠ y → j ≠ y → a i + a j = 0
  tips : ∀ ⦃i j⦄, G.Adj x i → G.Adj y i → G.Adj x j → G.Adj y j → i ≠ j → a i + a j = 0

def pulse : Fin 5 → Trit := ![0,1,2,1,2]

theorem rim_injective (d : Blink.Disk G x z) : Function.Injective z := by
  intro i j e
  have b := d.cycle j (i+1) (e ▸ d.rim i)
  have f : G.Adj (z j) (z (i-1)) := by
    rw [← e]
    simpa using (d.rim (i-1)).symm
  have a := d.cycle j (i-1) f
  exact (show ∀ i j : Fin 5,
      (i+1 = j+1 ∨ j = i+1+1) → (i-1 = j+1 ∨ j = i-1+1) → i = j by decide) i j b a

theorem arm (d : Blink.Disk G x z) (e : G.Adj x y) : ∃ a, Arm G x y a := by
  obtain ⟨k,rfl⟩ := d.full _ e
  classical
  let a := fun i => pulse (Function.invFun z i - k)
  have atz (i) : a (z i) = pulse (i - k) := by
    simp [a,Function.leftInverse_invFun (rim_injective d) i]
  refine ⟨a,?_,?_,?_,?_⟩
  · rw [atz,sub_self]; rfl
  · intro i b ne
    obtain ⟨j,rfl⟩ := d.full _ b
    rw [atz]
    exact (show ∀ i k : Fin 5, i ≠ k → pulse (i-k) ≠ 0 by decide +kernel) _ _
      (fun h => ne (congrArg z h))
  · intro i j b c f ni nj
    obtain ⟨s,rfl⟩ := d.full _ b
    obtain ⟨t,rfl⟩ := d.full _ f.symm
    rw [atz,atz]
    exact (show ∀ s t k : Fin 5, s ≠ k → t ≠ k → (t = s+1 ∨ s = t+1) →
      pulse (s-k) + pulse (t-k) = 0 by decide +kernel) _ _ _ (fun h => ni (congrArg z h))
        (fun h => nj (congrArg z h)) (d.cycle _ _ c)
  · intro i j b c f g ne
    obtain ⟨s,rfl⟩ := d.full _ b
    obtain ⟨t,rfl⟩ := d.full _ f
    rw [atz,atz]
    exact (show ∀ s t k : Fin 5, s ≠ t → (s = k+1 ∨ k = s+1) → (t = k+1 ∨ k = t+1) →
      pulse (s-k) + pulse (t-k) = 0 by decide +kernel) _ _ _ (fun h => ne (congrArg z h))
        (d.cycle _ _ c) (d.cycle _ _ g)

end Gram

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
