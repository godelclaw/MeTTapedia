import MettapediaFourColor.LocalPortSeamEnter

/-!
# Arbitrarily many requests with shared stars

A request can use any earlier path through fives and sixes, go inward
at a five-star, or branch at a six. No successful choice is part of
the input. The destinations are distinct, even for overlapping requests.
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
  {t s u : Finset W} {h x y v z : W} {p q r : W → Ink}
variable [G.LocallyFinite] [Finite W] [DecidableEq W]
variable {a : Finset W}

inductive Guide (G : SimpleGraph W) [G.LocallyFinite] (s a : Finset W) : W → Prop
  | path {x : W} : Pull G s a x → Guide G s a x
  | next {x : W} {b : Finset W} :
      Pull G s b x → (∀ j ∈ b, Guide G s a j) → Guide G s a x
  | star {x h : W} : FiveStar G s h → G.Adj h x → Guide G s a h → Guide G s a x

omit [DecidableEq W] [Finite W] in
theorem Guide.bind {c : Finset W} (e : Guide G s a x)
    (k : ∀ i ∈ a, Guide G s c i) : Guide G s c x := by
  induction e with
  | path l => exact .next l k
  | next g _ f => exact .next g f
  | star b h _ f => exact .star b h f

theorem Best.guide (b : Best G s p (Insert.insert x u) q) (out : x ∉ u)
    (d : Triple.Atlas R) (cuts : StarCuts d.geo) (plan : Guide G s a x) :
    ∃ h ∈ a, Brings G s u p q h := by
  induction plan generalizing q with
  | path l => exact b.pull out d l
  | next g _ f =>
    obtain ⟨i,m,away,r,e,t⟩ := b.pull out d g
    obtain ⟨h,a,c,w,l,k⟩ := f i m t away
    exact ⟨h,a,c,w,e.trans l,k⟩
  | star k a _ f =>
    obtain ⟨away,r,e,t⟩ := k.enter d cuts b out a
    obtain ⟨h,z,c,w,l,m⟩ := f t away
    exact ⟨h,z,c,w,e.trans l,m⟩

theorem Best.stars (b : Best G s p t q) (d : Triple.Atlas R)
    (cuts : StarCuts d.geo) (a : W → Finset W) (plans : ∀ i ∈ t, Guide G s (a i) i) :
    ∃ f : W → W, Set.InjOn f (↑t : Set W) ∧ (∀ i ∈ t, f i ∈ a i) ∧
    ∃ r, Vertex.Route (erase G (· ∈ s)) q r ∧ Best G s p (t.image f) r := by
  have b' : Best G s p (t ∪ ∅) q := by simpa
  obtain ⟨f,v,r,w,h⟩ := b'.deliverBy (by simp) a fun i m _ _ c out =>
    c.guide out d cuts (plans i m)
  rw [Finset.union_empty] at h
  exact ⟨f,Finset.card_image_iff.mp (b.same_size h).symm,v,r,w,h⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads
