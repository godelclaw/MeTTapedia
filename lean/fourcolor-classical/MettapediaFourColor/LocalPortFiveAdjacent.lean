import MettapediaFourColor.LocalPortFivePrice
import MettapediaFourColor.LocalPortCovers
import MettapediaFourColor.LocalPortJoint

/-!
# Adjacent holes cannot remain at a minimum

We allow every selected pentagon to touch others. If two holes
remain adjacent, the other four neighbours of the first must keep
all four colours. The alternating pairs cannot both be connected.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

theorem no_four {z : Fin 5 → W} (disk : Divides G z) :
    ¬Vertex.Covers G p (fun i : Fin 4 => z i.succ) := by
  intro cover
  let l := fun i : Fin 4 => z i.succ
  have inv : Function.Injective (p ∘ l) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨cover p .refl,by decide +kernel⟩).1
  let a := p (l 0) + p (l 2)
  have link (i j : Fin 4) (ij : i ≠ j) :
      (Vertex.chains G p (p (l i) + p (l j))).Reachable (l i) (l j) := by
    have nz : p (l i) + p (l j) ≠ 0 := fun h => ij (inv ((ink_zero _ _).mp h))
    obtain ⟨v,e,c⟩ := cover.partner .refl (i := i) (fun _ m => inv m) nz
    have val := (show ∀ x y : Ink, x + (x+y) = y by decide +kernel) (p (l i)) (p (l j))
    have same : v = j := inv (c.trans val)
    exact same ▸ e
  have s (i j : Fin 4) (n : i ≠ j) : p (l i) ≠ p (l j) := fun e => n (inv e)
  have colors : a = p (l 1) + p (l 3) ∧ bit a (p (l 1)) ≠ bit a (p (l 2)) :=
    (show ∀ i j k l : Ink, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      i+k = j+l ∧ bit (i+k) j ≠ bit (i+k) k by decide +kernel) _ _ _ _
      (s 0 1 (by decide)) (s 0 2 (by decide)) (s 0 3 (by decide))
      (s 1 2 (by decide)) (s 1 3 (by decide)) (s 2 3 (by decide))
  obtain ⟨j,ne,_,cut⟩ := disk p a 2 colors.2
  have o : between 2 j 1 ↔ between 2 j 3 := cut.fixed (link 0 2 (by decide))
  have b := link 1 3 (by decide)
  rw [← colors.1] at b
  have m : between 2 j 2 ↔ between 2 j 4 := cut.fixed b
  exact (show ∀ i : Fin 5, i ≠ 2 → (between 2 i 1 ↔ between 2 i 3) →
    ¬ (between 2 i 2 ↔ between 2 i 4) by decide +kernel) j ne o m

variable [DecidableEq W]

theorem fill_free (ok : Vertex.Proper (erase G (· ∈ t)) p)
    (a : Ink) (miss : ∀ ⦃j⦄, j ∉ t → G.Adj x j → p j ≠ a) :
    Vertex.Proper (erase G (· ∈ t.erase x)) (Function.update p x a) := by
  have fresh {i} (e : G.Adj x i) (outside : i ∉ t.erase x) :
      Function.update p x a x ≠ Function.update p x a i := by
    rw [Function.update_self,Function.update_of_ne e.symm.ne]
    exact (miss (fun n => outside (Finset.mem_erase.mpr ⟨e.symm.ne,n⟩)) e).symm
  intro i j e
  by_cases a : i = x
  · subst i; exact fresh e.2.2 e.2.1
  by_cases b : j = x
  · subst j; exact (fresh e.2.2.symm e.1).symm
  rw [Function.update_of_ne a,Function.update_of_ne b]
  exact ok ⟨fun h => e.1 (Finset.mem_erase.mpr ⟨a,h⟩),
    fun h => e.2.1 (Finset.mem_erase.mpr ⟨b,h⟩),e.2.2⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
