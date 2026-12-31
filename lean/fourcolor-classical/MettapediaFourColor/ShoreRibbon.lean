import MettapediaFourColor.ShoreArc

/-!
# A connected strip on each side of the separating cycle
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Region SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
variable {W : Type} {H : SimpleGraph W} {R : Data H}
  {A B : Set W} {x y u v : W} {k : ℕ} [NeZero k] {z : Fin k → W}

structure Ribbon (H : SimpleGraph W) (A : Set W) (z : Fin k → W) : Prop where
  arc : ∀ i, Solid H (near H A (z i))
  bond : ∀ i, ∃ u ∈ near H A (z i), u ∈ near H A (z (i+1))

section
variable [H.LocallyFinite] [Finite W]

theorem Fence.ribbon (s : Fence H A B z)
    (cyclic : R.IsVertexwiseCyclic) (tri : Triangular R)
    {i} (m : Site H A B (z i)) : Ribbon H A z := by
  have two (j : Fin k) : j + 1 ≠ j - 1 := by
    intro e
    exact s.width j (by rw [e,sub_add_cancel])
  rcases s.directed cyclic tri _ m with left|right
  · constructor
    · intro j
      have g := (left (j-1)).reverse tri
      rw [sub_add_cancel] at g
      exact Gate.arc cyclic tri s _ _ _ (two j) (left j) g
    intro j
    obtain ⟨v,h,c⟩ := (left j).1
    have e := across c tri
    obtain ⟨f,_⟩ := c
    exact ⟨v,⟨h,f⟩,h,e.symm⟩
  constructor
  · intro j
    have g := (right (j-1)).reverse tri
    rw [sub_add_cancel] at g
    exact Gate.arc cyclic tri s _ _ _ (two j).symm g (right j)
  intro j
  obtain ⟨v,h,c⟩ := (right j).2
  have e := across c tri
  obtain ⟨_,f,_⟩ := c
  exact ⟨v,⟨h,f⟩,h,e⟩
end

variable (s : Fence H A B z) (r : Ribbon H A z) (conn : H.Connected)
include s r conn

theorem Ribbon.along (p : W → Prop)
    (step : ∀ ⦃i j⦄, i ∈ A → j ∈ A → H.Adj i j → p i → p j)
    (a : x ∈ A) (w : p x) (j) : ∀ y ∈ near H A (z j), p y := by
  have hit : ∃ i, ∃ v ∈ near H A (z i), p v := by
    by_contra no
    have closed : ∀ ⦃i l⦄, H.Adj i l → i ∈ A ∧ p i → l ∈ A ∧ p l := by
      rintro i l g ⟨u,n⟩
      by_cases k : l ∈ A
      · exact ⟨k,step u k g n⟩
      obtain ⟨f,rfl⟩ := s.all _ k (fun h => s.cut u h g)
      exact (no ⟨f,i,⟨u,g.symm⟩,n⟩).elim
    exact (s.outside j).1 (travel (t := fun i => i ∈ A ∧ p i)
      closed (conn x (z j)) ⟨a,w⟩).1
  obtain ⟨i,v,u,hv⟩ := hit
  have all (t : Fin k) {u v} (h : u ∈ near H A (z t)) (g : v ∈ near H A (z t)) :
      p u → p v :=
    r.arc t p (fun _ _ h g => step h.1 g.1) h g
  let ready (t : Fin k) := ∀ y ∈ near H A (z t), p y
  refine follow ready i (fun _ d => all _ u d hv) ?_ j
  intro t a y b
  obtain ⟨v,h,g⟩ := r.bond t
  exact all _ g b (a v h)

theorem Ribbon.connected : Solid H A := by
  intro p h a b l k t
  by_contra n
  obtain ⟨v,g,_⟩ := r.bond 0
  have m := r.along s conn p h l t 0 v g
  exact r.along s conn (fun u => ¬ p u)
    (fun _ _ f w a q z => q (h w f a.symm z)) k n 0 v g m

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
