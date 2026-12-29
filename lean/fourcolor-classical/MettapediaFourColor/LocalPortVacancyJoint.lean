import MettapediaFourColor.LocalPortVacancy
import MettapediaFourColor.LocalPortFiveReach

/-!
# Simultaneous movement to possibly different sets of targets

Choose each destination in the field produced by the previous moves.
At a minimum no two holes can be sent to the same vertex. The proof
returns the matching to the target sets and its joint witness.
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

variable [G.LocallyFinite] [Finite W] [DecidableEq W]

omit [G.LocallyFinite] [Finite W] in
theorem Best.deliverBy (b : Best G s p (t ∪ u) q) (dis : Disjoint t u)
    (a : W → Finset W)
    (plans : ∀ i ∈ t, ∀ {w q}, Best G s p (insert i w) q → i ∉ w →
      ∃ j ∈ a i, j ∉ w ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
        Best G s p (insert j w) r) :
    ∃ f : W → W, (∀ i ∈ t, f i ∈ a i) ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
      Best G s p (t.image f ∪ u) r := by
  induction t using Finset.induction_on generalizing q u with
  | empty => exact ⟨id,by simp,q,.refl,by simpa using b⟩
  | @insert x t out ih =>
    rw [Finset.insert_union] at b
    rw [Finset.disjoint_insert_left] at dis
    have away : x ∉ t ∪ u := by simp [out,dis.1]
    obtain ⟨y,m,n,v,k,c⟩ := plans x (Finset.mem_insert_self _ _) b away
    have nt : y ∉ t := fun z => n (Finset.mem_union.mpr (.inl z))
    rw [← Finset.union_insert] at c
    obtain ⟨f,l,z,path,e⟩ := ih c (Finset.disjoint_insert_right.mpr ⟨nt,dis.2⟩)
      (fun i mi => plans i (Finset.mem_insert_of_mem mi))
    let g := Function.update f x y
    have atx : g x = y := Function.update_self _ _ _
    have rest (i) (mi : i ∈ t) : g i = f i :=
      Function.update_of_ne (by rintro rfl; contradiction) _ _
    refine ⟨g,?_,z,k.trans path,?_⟩
    · intro i mi
      rcases Finset.mem_insert.mp mi with rfl|a
      · rwa [atx]
      rw [rest i a]
      exact l _ a
    rw [Finset.image_insert,atx,Finset.image_congr rest,Finset.insert_union,← Finset.union_insert]
    exact e

theorem Best.deliver (b : Best G s p (t ∪ u) q) (dis : Disjoint t u)
    (d : Triple.Atlas R) (a : W → Finset W) (plans : ∀ i ∈ t, Pull G s (a i) i) :
    ∃ f : W → W, (∀ i ∈ t, f i ∈ a i) ∧ ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧
      Best G s p (t.image f ∪ u) r := by
  exact b.deliverBy dis a fun i m _ _ c out => c.pull out d (plans i m)

theorem Best.joint (b : Best G s p t q) (d : Triple.Atlas R)
    (a : W → Finset W) (plans : ∀ i ∈ t, Pull G s (a i) i) :
    ∃ f : W → W, Set.InjOn f (↑t : Set W) ∧ (∀ i ∈ t, f i ∈ a i) ∧
    ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (t.image f) r := by
  have b' : Best G s p (t ∪ ∅) q := by simpa
  obtain ⟨f,v,r,w,h⟩ := b'.deliver (by simp) d a plans
  rw [Finset.union_empty] at h
  exact ⟨f,Finset.card_image_iff.mp (b.same_size h).symm,v,r,w,h⟩

theorem Best.place (b : Best G s p t q) (d : Triple.Atlas R)
    (a : Finset W) (plans : ∀ i ∈ t, Pull G s a i) :
    ∃ u ⊆ a, ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p u r := by
  obtain ⟨f,_,m,w,l,c⟩ := b.joint d (fun _ => a) plans
  exact ⟨_,Finset.image_subset_iff.mpr m,w,l,c⟩

theorem settle (d : Triple.Atlas R)
    (ok : Vertex.Proper (erase G (· ∈ s)) p)
    (a : Finset W) (plans : ∀ i ∈ s, Pull G s a i) :
    ∃ t ⊆ a, ∃ q, Best G s p t q := by
  obtain ⟨u,r,b⟩ := best ok
  obtain ⟨t,m,q,_,c⟩ := b.place d a (fun i h => plans i (b.sub h))
  exact ⟨t,m,q,c⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
