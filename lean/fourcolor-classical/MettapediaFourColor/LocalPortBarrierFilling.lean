import MettapediaFourColor.LocalPortBarrierOmit
import MettapediaFourColor.LocalPortBarrierRim

/-!
# Alternating fillings with a common exterior matching

Use a fixed involution of the numbered rim supported by actual edges.
Every exterior matching can be extended along either alternation.
The same input graph of exterior edges occurs in both extensions.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} {K : SimpleGraph V} {n : ℕ} {u : Fin n ↪ V}
  {s t : Fin n → Fin n} {M : SimpleGraph V}

variable [DecidableEq V]

def rimSet (u : Fin n ↪ V) := Finset.univ.image u

theorem on_rim (u : Fin n ↪ V) (i : Fin n) : u i ∈ rimSet u :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem rim_card (u : Fin n ↪ V) : (rimSet u).card = n := by
  rw [rimSet,Finset.card_image_of_injective _ u.injective,Finset.card_univ,Fintype.card_fin]

structure Scheme (K : SimpleGraph V) (u : Fin n ↪ V) (s : Fin n → Fin n) : Prop where
  back : Function.Involutive s
  side : ∀ i, K.Adj (u i) (u (s i))

theorem Scheme.ring (a : Scheme K u s) (b : Scheme K u t)
    (diff : ∀ i, s i ≠ t i) : Ringed K (rimSet u) := by
  intro i h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨_,on_rim u _,_,on_rim u _,a.side j,b.side j,u.injective.ne (diff j)⟩

def fill (M : SimpleGraph V) (u : Fin n ↪ V) (s : Fin n → Fin n) :=
  M ⊔ fromRel (fun i j => ∃ k, u k = i ∧ u (s k) = j)

omit [DecidableEq V] in
theorem Scheme.read (a : Scheme K u s) (i j : V) :
    (fill M u s).Adj i j ↔ M.Adj i j ∨ ∃ k, u k = i ∧ u (s k) = j := by
  apply or_congr_right
  constructor
  · rintro ⟨_,h|⟨k,rfl,rfl⟩⟩
    · exact h
    exact ⟨s k,rfl,congrArg u (a.back k)⟩
  rintro ⟨k,rfl,rfl⟩
  exact ⟨(a.side k).ne,.inl ⟨k,rfl,rfl⟩⟩

theorem OutsidePair.complete (p : OutsidePair K M (rimSet u)) (a : Scheme K u s) :
    Local.Full K (fill M u s) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j h
    rcases (a.read i j).mp h with e|⟨k,rfl,rfl⟩
    · exact p.sub e
    exact a.side _
  · intro i j k ij ik
    rcases (a.read i j).mp ij with e|⟨l,rfl,rfl⟩
    · rcases (a.read i k).mp ik with f|⟨l,rfl,rfl⟩
      · exact p.unique e f
      exact (p.out e (on_rim u l)).elim
    rcases (a.read _ _).mp ik with f|⟨m,q,rfl⟩
    · exact (p.out f (on_rim u l)).elim
    exact congrArg (fun v => u (s v)) (u.injective q).symm
  intro i
  by_cases h : i ∈ rimSet u
  · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,(a.read _ _).mpr (.inr ⟨k,rfl,rfl⟩)⟩
  obtain ⟨j,e⟩ := p.meet i h
  exact ⟨j,.inl e⟩

omit [DecidableEq V] in
theorem Scheme.common (a : Scheme K u s) (b : Scheme K u t) (diff : ∀ i, s i ≠ t i)
    (M : SimpleGraph V) : fill M u s ⊓ fill M u t = M := by
  ext i j
  rw [inf_adj,a.read,b.read]
  constructor
  · rintro ⟨e|⟨l,rfl,rfl⟩,f⟩
    · exact e
    rcases f with f|⟨m,h,e⟩
    · exact f
    have := u.injective h
    subst m
    exact (diff l (u.injective e).symm).elim
  exact fun e => ⟨.inl e,.inl e⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
