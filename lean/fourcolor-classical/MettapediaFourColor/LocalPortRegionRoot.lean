import MettapediaFourColor.LocalPortRegionRelay

/-!
# Minimal separating sides exist before making any parity test

At an opening, force a different matching edge at the first endpoint
by using the given one-gap data at a neighbouring edge. The difference
with the old matching gives a legal side separating the two incident
faces. Minimize it by inclusion with either incident face as root.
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
variable {d : K.Dart} {B : Face D → F2}

def side (B : Face D → F2) := Finset.univ.filter fun u => B u = 1

structure Opens (M : SimpleGraph V) (d : K.Dart) (B : Face D → F2) : Prop where
  legal : Legal D M B
  inside : B (left D d) = 1
  outside : B (outer D d) = 0

structure Small (M : SimpleGraph V) (d : K.Dart) (B : Face D → F2) : Prop
    extends Opens M d B where
  least : ∀ A, Opens M d A → side A ⊆ side B → side B ⊆ side A

theorem Opens.minimize (o : Opens M d B) : ∃ A, Small M d A ∧ side A ⊆ side B := by
  let s := Finset.univ.filter (fun A => Opens M d A ∧ side A ⊆ side B)
  have ex : s.Nonempty := ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,o,Finset.Subset.refl _⟩⟩
  obtain ⟨A,u,t⟩ := Finset.exists_min_image s (fun a => (side a).card) ex
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp u).2
  refine ⟨A,⟨a,?_⟩,b⟩
  intro E h sub
  have v : E ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,sub.trans b⟩
  exact (Finset.eq_of_subset_of_card_le sub (t E v)).symm.subset

include sphere g in
theorem starts (m : Local.Full K M) (marked : M.Adj d.fst d.snd)
    (all : ∀ i j, K.Adj i j → ∃ F H, Partner K F H i j) :
    ∃ B, Small M d (D := D) B := by
  obtain ⟨k,_,e,_,ne,_⟩ := arms g d.adj
  obtain ⟨F,H,t⟩ := all _ _ e
  obtain ⟨B,l,eq⟩ := reach sphere g m t.first
  have diff : B (left D d) ≠ B (outer D d) := by
    apply (free_at d).mp
    by_contra off
    have q : F.Adj d.fst d.snd := by
      rw [← eq]
      exact .inl ⟨marked,off⟩
    exact ne (t.first.unique q t.mark.1)
  let A := fun u => B u + B (outer D d)
  have a : Opens M d (D := D) A := by
    refine ⟨?_,(show ∀ x y : F2, x ≠ y → x+y = 1 by decide +kernel) _ _ diff,?_⟩
    · intro z f same
      exact congrArg (· + B (outer D d)) (l z f (add_right_cancel same))
    exact (show ∀ x : F2, x+x = 0 by decide +kernel) _
  exact a.minimize.imp fun _ h => h.1

include sphere g in
theorem supplied {z : V → F2} {U : Finset V} (state : Residual K (around D) z U)
    (p : Partner K M H d.fst d.snd) :
    (∃ B, Small M d (D := D) B) ∧ (∃ B, Small M d.symm (D := D) B) :=
  ⟨starts sphere g p.first p.mark.1 state.singles,
    starts sphere g p.first p.mark.1.symm state.singles⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
