import MettapediaFourColor.LocalPortBarrierTips

/-!
# From six odd contractions to one usable pair of ports

At each port we omit its own tip from the contraction. A cut
inside the rim supplies the required matching. Exchanging whole
alternating paths selects consecutive positions.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)

variable {p u : Fin 6 ↪ V} {i j : Fin 6}
variable {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

def usable (K : SimpleGraph V) (W : Finset V) (u : Fin 6 ↪ V) :=
  Bare K (halo W u) ∨ ∃ i j : Fin 6, i.val + 1 = j.val ∧ Allows K (halo W u) (u i) (u j)

omit [Fintype V] [DecidableRel K.Adj] in
theorem Spokes.parts (r : Spokes K W p u) (i : Fin 6) :
    let Z := (rimSet u).erase (u i)
    (halo W u).erase (u i) = Z ∪ W ∧ Z.card = 5 ∧
    Disjoint Z W ∧ (∀ t ∈ Z, ∃ v ∈ W, K.Adj t v) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · ext t
    by_cases h : t = u i
    · simp [halo,h,r.away]
    simp [halo,h]
  · rw [Finset.card_erase_of_mem (on_rim u i),rim_card]
  · apply Finset.disjoint_left.mpr
    intro v h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
    exact r.away _
  intro t h
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
  exact ⟨_,r.inside k,(r.edge k).symm⟩

omit [DecidableRel K.Adj] in
theorem Spokes.interior (r : Spokes K W p u) (sub : A ⊆ W) (out : p i ∉ A) :
    Apart K A ((halo W u).erase (u i))ᶜ := by
  have inside {t : V} (h : t ∈ W) : t ∈ (halo W u).erase (u i) :=
    Finset.mem_erase.mpr ⟨fun e => r.away _ (e ▸ h),Finset.mem_union_right _ h⟩
  refine ⟨Finset.disjoint_left.mpr (fun _ a b => Finset.mem_compl.mp b (inside (sub a))),?_⟩
  intro t s ta hs e
  have off : s ∉ W := fun m => Finset.mem_compl.mp hs (inside m)
  obtain ⟨k,rfl,rfl⟩ := r.all t (sub ta) s off e
  have ne : k ≠ i := fun f => out (f ▸ ta)
  exact Finset.mem_compl.mp hs (Finset.mem_erase.mpr ⟨u.injective.ne ne,tip_mem W u k⟩)

include sphere g in
theorem Spokes.route (internal : CubicDualInternallySixConnected K) (r : Spokes K W p u)
    (width : cost K W ≤ 6)
    (budget : ∀ i, ∃ A ⊆ W, p i ∉ A ∧
      ((W.card = 6 ∧ 9 ≤ cost K A) ∨ (W.card = 8 ∧ 11 ≤ cost K A ∧
        ((∀ L, 13 ≤ (same K L).card) ∨
          ∃ x ∈ (rimSet u).erase (u i), ∃ y ∈ (rimSet u).erase (u i), K.Adj x y)))) :
    usable K W u := by
  apply consecutive (n := 5) u (tip_mem W u)
  intro i
  apply r.cross i
  let T := (halo W u).erase (u i)
  obtain ⟨A,sub,off,bounds⟩ := budget i
  obtain ⟨eq,h,dis,near⟩ := r.parts i
  have size : T.card = 5 + W.card := by
    unfold T
    rw [eq,Finset.card_union_of_disjoint dis,h]
  have forms : W.card = 6 ∨ W.card = 8 := bounds.imp And.left And.left
  have small : cost K T ≤ 11 := by
    unfold T
    rw [eq]
    have := grow g dis near
    omega
  have odd : Odd T.card := by rw [Nat.odd_iff]; omega
  have inside : p i ∈ T := Finset.mem_erase.mpr
    ⟨fun e => r.away _ (e ▸ r.inside i),Finset.mem_union_right _ (r.inside i)⟩
  refine lift_crossing inside (shrink_matching (W := T) (A := A) g sphere internal odd
    (by omega) small
    (r.interior sub off) ?_ inside)
  intro B _
  have low := surface_bound g sphere (A ∪ B) (A := ∅) (Finset.empty_subset _) (by simp)
  rcases bounds with ⟨_,_⟩ | ⟨_,_,many|⟨x,hx,y,hy,e⟩⟩
  · omega
  · have := many (A ∪ B)
    omega
  have t := grow_edge g dis near hx hy e
  rw [← eq] at t
  change cost K T + 2 ≤ _ at t
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
