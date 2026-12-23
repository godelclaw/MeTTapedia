import MettapediaFourColor.LocalPortCarry
import MettapediaFourColor.LocalContactSupply

/-!
# Where a retained perfect matching can take a gap

The primal test uses the two components of the complementary
two-factor. The dual test deletes a candidate destination and asks
whether any path of the retained difference survives. They select
exactly the same edges in the absence of a Tait colouring.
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

variable {a : Ink} {F H : SimpleGraph V}

omit [DecidableEq V] in
theorem site_of_field (g : Geometry G) (nt : ¬TaitColorable G)
    (t : Opened G n.fst n.snd h) (full : Full G F)
    (nz : a ≠ 0) (same : inkPair G h a = F) :
    Site G F n.fst n.snd := by
  have s := (t.stalled g).mp (not_not.mp (mt (t.colour g) nt))
  have eq : tracks G h a = G \ F := by rw [tracks,same]
  exact s.site g full nz eq (eq ▸ s.apart g nt nz)

include sphere in
theorem site_iff (g : Geometry G) (nt : ¬TaitColorable G)
    (w : Partner G F H m.fst m.snd) (ne : m.edge ≠ n.edge)
    (b : Reads D m.fst m.snd p (duet F H)) :
    Site G F n.fst n.snd ↔ F.Adj n.fst n.snd ∧ Breaks D m n p (0,1) := by
  have e := break_iff sphere g ne (w.flow g).toSingle b (by decide : ((0,1) : Ink) ≠ 0)
  rw [w.first_track] at e
  rw [e]
  constructor
  · rintro ⟨K,t⟩
    exact ⟨_,entry (t.flow g).toSingle,t.first_track.symm⟩
  rintro ⟨h,t,same⟩
  exact site_of_field g nt t w.first (by decide : ((0,1) : Ink) ≠ 0) same.symm

include sphere in
theorem link_iff (g : Geometry G) (nt : ¬TaitColorable G)
    (w : Partner G F H m.fst m.snd) (ne : m.edge ≠ n.edge)
    (b : Reads D m.fst m.snd p (duet F H)) :
    Link G F m.fst m.snd n.fst n.snd ↔ F.Adj n.fst n.snd ∧ Breaks D m n p (0,1) :=
  (w.sites g (w.split g nt)).symm.trans (site_iff sphere g nt w ne b)

theorem disk_window (l : left D m = u) (r : left D n = u) :
    disk D u ≤ window D m n := by
  rintro _ _ ⟨i,j,k,d,rfl,rfl⟩
  have off (t : G.Dart) (e : left D t = u) : d.edge ≠ t.edge := by
    intro z
    rcases (dart_edge_eq_iff d t).mp z with rfl|rfl
    · exact i e
    exact j e
  exact ⟨k,d,off _ l,off _ r,rfl,rfl⟩

include sphere in
theorem turn_relay (g : Geometry G) (l : left D m = u) (r : left D n = u)
    (s : Opened G m.fst m.snd f) (t : Opened G n.fst n.snd h)
    (nz : a ≠ 0) (same : inkPair G f a = inkPair G h a) : Relay D u m f n h := by
  obtain ⟨p,b⟩ := integrate D sphere g s
  obtain ⟨q,c⟩ := integrate D sphere g t
  have x : Model D u p m f := ⟨l,s,p,b,fun _ _ => rfl⟩
  have y : Model D u q n h := ⟨r,t,q,c,fun _ _ => rfl⟩
  exact ⟨p,q,x,y,Vertex.from_support x.proper y.proper nz
    (fun _ _ e => common_fixed b s c t same (disk_window l r e))⟩

include sphere in
theorem turn_tour (g : Geometry G) (l : left D m = u) (r : left D n = u)
    (small : (rim D u).card ≤ 6) (s : Opened G m.fst m.snd f)
    (t : Opened G n.fst n.snd h) (nz : a ≠ 0) (same : inkPair G f a = inkPair G h a) :
    Tour D u (m,f) (n,h) := by
  obtain ⟨p,b⟩ := integrate D sphere g s
  have x : Model D u p m f := ⟨l,s,p,b,fun _ _ => rfl⟩
  exact (relay_iff sphere g x small).mp (turn_relay sphere g l r s t nz same)

end
end FourColor.Augment.Local.Port.Dual
