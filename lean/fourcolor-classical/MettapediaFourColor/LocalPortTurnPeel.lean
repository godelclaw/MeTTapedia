import MettapediaFourColor.LocalPortTurnPressure

/-!
# Colour outside a connected seed without a degree ceiling

Keep the seed empty. Enlarge it by one exposed vertex, recurse, then
put back the vertex using any colour missed by at most three neighbours.
This also works for arbitrary lists of four colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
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

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable [Fintype W] [DecidableEq W]

inductive Peel (G : SimpleGraph W) : Finset W → Prop
  | full : Peel G Finset.univ
  | step {s : Finset W} {x : W} : x ∉ s → (spokesIn G sᶜ x).card ≤ 3 →
      Peel G (Insert.insert x s) → Peel G s

theorem Peel.lists (e : Peel G t) {C : Type} [Inhabited C]
    (lists : W → Finset C) (size : ∀ i, 4 ≤ (lists i).card) :
    ∃ p : W → C, (∀ i ∉ t, p i ∈ lists i) ∧
      ∀ ⦃i j⦄, G.Adj i j → i ∉ t → j ∉ t → p i ≠ p j := by
  classical
  induction e with
  | full => exact ⟨fun _ => default,by simp,by simp⟩
  | @step s x _ small _ ih =>
    obtain ⟨p,m,h⟩ := ih
    have spare : ¬lists x ⊆ (spokesIn G sᶜ x).image p := by
      intro sub
      have := (Finset.card_le_card sub).trans Finset.card_image_le
      have := size x
      omega
    obtain ⟨c,mc,free⟩ := Finset.not_subset.mp spare
    have avoid (j) (out : j ∉ s) (a : G.Adj x j) : c ≠ p j :=
      fun z => free (Finset.mem_image.mpr
        ⟨j,mem_spokesIn.mpr ⟨Finset.mem_compl.mpr out,a⟩,z.symm⟩)
    refine ⟨Function.update p x c,?_,?_⟩
    · intro i mi
      by_cases l : i = x
      · subst i
        rwa [Function.update_self]
      rw [Function.update_of_ne l]
      exact m i (by simp [l,mi])
    intro i j ij mi mj
    by_cases l : i = x
    · subst i
      rw [Function.update_self,Function.update_of_ne ij.ne.symm]
      exact avoid _ mj ij
    by_cases z : j = x
    · subst j
      rw [Function.update_self,Function.update_of_ne l]
      exact (avoid _ mi ij.symm).symm
    rw [Function.update_of_ne z,Function.update_of_ne l]
    exact h ij (by simp [l,mi]) (by simp [z,mj])

theorem Peel.field (e : Peel G t) : ∃ p, Vertex.Proper (erase G (· ∈ t)) p := by
  obtain ⟨p,_,h⟩ := e.lists (fun _ => (Finset.univ : Finset Ink)) (fun _ => by decide)
  exact ⟨p,fun _ _ z => h z.2.2 z.1 z.2.1⟩

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include geo

theorem peel (c : G.Preconnected) (balance : Euler G)
    (k : Together G t) (n : t.Nonempty) (few : (remote G t).card < 6) : Peel G t := by
  suffices claim : ∀ j : ℕ, ∀ s : Finset W, t ⊆ s → Together G s →
      Fintype.card W ≤ s.card + j → Peel G s from
    claim (Fintype.card W) t (Finset.Subset.refl _) k (by omega)
  intro j
  induction j with
  | zero =>
    intro s _ _ b
    rw [Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ _) (by omega))]
    exact .full
  | succ j ih =>
    intro s sub l b
    by_cases h : s = Finset.univ
    · rw [h]; exact .full
    obtain ⟨x,out,adj,v⟩ := pressure geo c balance l (n.mono sub) h sub few
    apply Peel.step out (positive_boundary geo adj v)
    obtain ⟨y,m⟩ := adj
    obtain ⟨m',u⟩ := mem_spokesIn.mp m
    apply ih _ (sub.trans (Finset.subset_insert x s)) (l.attach m' u)
    rw [Finset.card_insert_of_notMem out]
    omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
