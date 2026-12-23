import MettapediaFourColor.LocalPortDetour

/-!
# From a short contact to a specified exit

Starting anywhere on a pentagon, reach its short contact, normalize
there, and retain four reversible detours. Then continue from the
very same state to a prescribed edge of the pentagon. Read the
resulting pair from the other side. The two legs are composable
even when the other side of the final edge is arbitrarily large.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

variable {d : G.Dart} {z : Station G}

/-- A record of a single route, including both intermediate matchings. -/
def Via (D : Data G) (z : Station G) (d n : G.Dart) :=
  ∃ F H K L, Partner G F H d.fst d.snd ∧ Partner G K L n.fst n.snd ∧
    Roam D z (d,duet F H) ∧ FourDetours D d (duet F H) ∧
    Roam D (d,duet F H) (n.symm,duet K L)

theorem Via.arrival (v : Via D z d n) :
    ∃ K L, Partner G K L n.symm.fst n.symm.snd ∧ Roam D z (n.symm,duet K L) := by
  obtain ⟨_,_,_,_,_,l,h,_,w⟩ := v
  exact ⟨_,_,l.rev,h.trans w⟩

include sphere in
theorem via (g : Geometry G) (nt : ¬TaitColorable G) (s : Valid z) (r : Reached D z u)
    (five : (rim D u).card = 5) (at_d : left D d = u) (short : Short D (outer D d))
    (at_n : left D n = u) : Via D z d n := by
  have lock : Sealed D z := not_not.mp (mt (finish_of_not_sealed g s) nt)
  obtain ⟨m,rfl,f,w⟩ := r
  have hit := Hit.next w (pentagon sphere g rfl (travel_valid s w) five at_d)
  obtain ⟨F,H,b,e,_⟩ := lock.pair g hit
  rw [← at_d] at five at_n
  have four : Contact.FourWays D F H d := by
    rcases Contact.four D sphere g d five short b with v|v|v
    · exact (nt (v.colour b g)).elim
    · exact (nt (v.colour b.symm g)).elim
    exact v
  have l : Valid (d,duet F H) := travel_valid s e
  have keep : Sealed D (d,duet F H) := fun _ _ h => lock _ _ (e.trans h)
  have pick : Hit D (d,duet F H) n :=
    Hit.next .refl (pentagon sphere g rfl l five at_n)
  obtain ⟨K,L,c,h,_⟩ := keep.pair g pick
  have len : (rim D (outer D d)).card ≤ 6 := by unfold Short at short; omega
  exact ⟨F,H,K,L,b,c,e,branches sphere g b (by omega) len four,h.tail (.reverse n _)⟩

theorem short_dart (good : ShortFaces.Good D.toRotationSystem u) :
    ∃ d : G.Dart, left D d = u ∧ Short D (outer D d) := by
  rcases good.2 with ⟨d,a,b⟩|many
  · exact ⟨d,(on_rim _).mp a,.inl b⟩
  obtain ⟨d,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) many)
  exact ⟨d,(on_rim _).mp (Finset.mem_filter.mp h).1,.inr (Finset.mem_filter.mp h).2⟩

include sphere in
theorem to_large (g : Geometry G) (s : Valid z)
    (high : 7 ≤ (rim D (left D m)).card) (five : (rim D (outer D m)).card = 5) :
    ∃ u, Reached D z u ∧ 7 ≤ (rim D u).card := by
  rcases everywhere_or_long sphere g s with ⟨u,v,b⟩|all
  · refine ⟨u,v,?_⟩
    have low : 5 ≤ (rim D u).card := Contact.girth D sphere g u
    unfold Short at b
    omega
  rcases all m with a|⟨_,e,_⟩
  · exact ⟨_,a,high⟩
  omega

end
end FourColor.Augment.Local.Port.Dual
