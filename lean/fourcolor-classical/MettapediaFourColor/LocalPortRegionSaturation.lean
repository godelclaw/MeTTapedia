import MettapediaFourColor.LocalPortRegionInverse

/-!
# A closed family contains every incoming state

Count a single predecessor for each state by copying the free phases.
This gives an injection of a finite closed family into itself. Hence
every member has its distinguished predecessor inside. Since every
input at one protected choice can use every output, closure also forces
all other incoming states, with no restriction on the earlier matching.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
namespace Five
variable {w : Fin 5 → V} {a b : Fin 5} {N : SimpleGraph V}


variable {S : Set (Stage K w)} {s t u : Stage K w}

/-- Closure quantifies over complete partners before any test for success. -/
structure Closed (D : Data K) (S : Set (Stage K w)) : Prop where
  split : ∀ s ∈ S, s.Split
  next : ∀ s ∈ S, ∀ N, Allows D s N → ∃ t ∈ S, Follows D s t ∧ t.now = N

namespace Closed

omit [Fintype V] [DecidableEq V] in
theorem forward (h : Closed D S) (m : s ∈ S) (f : Follows D s t) : t ∈ S := by
  obtain ⟨u,n,d,e⟩ := h.next _ m _ f.allows
  have eq : u = t := Stage.equal (d.mark.trans f.mark.symm) (d.keep.trans f.keep.symm) e
  exact eq ▸ n

include sphere g in
theorem permutation (r : Facial D w) (h : Closed D S) :
    ∃ e : Equiv.Perm S, ∀ s : S, Follows D s.val (e s).val ∧ CopiesTo s.val (e s).val.now := by
  have each (s : S) : ∃ t : S, Follows D s.val t.val ∧ CopiesTo s.val t.val.now := by
    obtain ⟨N,a,b⟩ := distinguished sphere g r (h.split _ s.property)
    obtain ⟨t,n,d,e⟩ := h.next _ s.property _ a
    exact ⟨⟨t,n⟩,d,e.symm ▸ b⟩
  choose f hf using each
  have inj : Function.Injective f := by
    intro s u eq
    have d := hf s
    rw [eq] at d
    exact Subtype.ext (d.1.inject g (hf u).1 d.2 (hf u).2)
  exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,hf⟩

include sphere g in
theorem incoming (r : Facial D w) (h : Closed D S) (m : t ∈ S) :
    ∃ s ∈ S, Follows D s t ∧ CopiesTo s t.now := by
  obtain ⟨e,a⟩ := h.permutation sphere g r
  let v : S := ⟨t,m⟩
  have d := a (e.symm v)
  rw [e.apply_symm_apply] at d
  exact ⟨_,(e.symm v).property,d⟩

include sphere g in
theorem backward (r : Facial D w) (h : Closed D S) (m : t ∈ S)
    (f : Follows D s t) : s ∈ S := by
  obtain ⟨u,n,b,_⟩ := h.incoming sphere g r m
  have p := h.split _ n
  unfold Stage.Split at p
  obtain ⟨i,j⟩ := f.inputs b
  rw [← i,← j] at p
  obtain ⟨N,a,c⟩ := distinguished sphere g r (s := s) p
  obtain ⟨v,tv,d,e⟩ := h.next _ n _ (f.interchange b a)
  have link : Follows D s v :=
    ⟨by rw [d.mark,i],by rw [d.keep,j],by rw [e]; exact a.2⟩
  obtain ⟨x,nx,y,z⟩ := h.incoming sphere g r tv
  rw [link.inject g y (e.symm ▸ c) z]
  exact nx

end Closed

end Five

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
