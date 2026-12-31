import MettapediaFourColor.LocalSupportGap

/-!
# Exactly which colourings admit paired suppression
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

variable [Fintype V] [DecidableRel G.Adj]
  {b z : Sym2 V → Ink}

theorem restrict (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (blank : ∀ ⦃i j⦄, (F ⊔ H).Adj i j → b s(i, j) = 0)
    (l : Lift G F H b z) : ∃ t, Gaps G F H b t := by
  obtain ⟨sol,agrees,common⟩ := l
  choose p hp using m.hit
  choose q hq using n.hit
  let a := fun i => z s(i, p i)
  let c := fun i => if mark F H i then (0 : Ink) else z s(i, q i)
  have readF (i j) (e : F.Adj i j) : a i = z s(i, j) := by
    unfold a
    rw [m.unique (hp i) e]
  have readH (i j) (e : H.Adj i j) :
      c i = if mark F H i then (0 : Ink) else z s(i, j) := by
    unfold c
    rw [n.unique (hq i) e]
  have un (i j) (e : H.Adj i j) : mark F H i ↔ F.Adj i j := by
    refine ⟨?_,fun u => ⟨_,u,e⟩⟩
    rintro ⟨k,s,r⟩
    exact n.unique r e ▸ s
  have hold : ∀ ⦃i j⦄, (F ⊔ H).Reachable i j → a i = a j :=
    fun i j r => common (hp i) (hp j) r
  have A : ∀ ⦃i j⦄, F.Adj i j → a i = a j := fun _ _ e => hold (Adj.reachable (.inl e))
  have C : ∀ ⦃i j⦄, H.Adj i j → c i = c j := by
    intro i j e
    rw [readH i j e, readH j i e.symm, un _ _ e,un _ _ e.symm,Sym2.eq_swap,
      show F.Adj j i ↔ F.Adj i j from adj_comm F _ _]
  have at_edge {i j} (e : G.Adj i j) : b s(i, j) = (z + put F a + put H c) s(i, j) := by
    simp only [Pi.add_apply,put_at A,put_at C]
    by_cases v : H.Adj i j
    · rw [blank (.inr v),ite_eq_left v,readH _ _ v,un _ _ v]
      by_cases u : F.Adj i j
      · simp [u,readF _ _ u]
      simp [u]
    rw [ite_eq_right v,add_zero]
    by_cases u : F.Adj i j
    · rw [blank (.inl u),ite_eq_left u,readF _ _ u,ink_twice]
    rw [ite_eq_right u,add_zero,agrees ⟨e,not_or.mpr ⟨u,v⟩⟩]
  refine ⟨a + c, blank,fun _ _ e => (agrees e) ▸ sol.2 e.1, ?_, ?_, ?_⟩
  · have flow := (sol.1.add (put_load g m A)).add (put_load g n C)
    rw [zero_add] at flow
    intro i j k l ij ik il jk jl kl
    rw [at_edge ij,at_edge ik,at_edge il]
    exact flow i j k l ij ik il jk jl kl
  · intro i j e
    exact congrArg₂ (· + ·) (hold (Adj.reachable (.inr e))) (C e)
  intro i
  refine ⟨a i,sol.2 (m.sub (hp i)),?_⟩
  intro j r
  rw [hold r,Pi.add_apply]
  by_cases h : mark F H j
  · simp [c,h]
  simp [c,h,sol.2 (n.sub (hq j))]

theorem exact_lift (g : Geometry G) (m : Local.Full G F) (n : Local.Full G H)
    (blank : ∀ ⦃i j⦄, (F ⊔ H).Adj i j → b s(i, j) = 0) :
    (∃ t, Gaps G F H b t) ↔ ∃ z, Lift G F H b z := by
  exact ⟨fun ⟨_,w⟩ => lift g m n w,fun ⟨_,l⟩ => restrict g m n blank l⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
