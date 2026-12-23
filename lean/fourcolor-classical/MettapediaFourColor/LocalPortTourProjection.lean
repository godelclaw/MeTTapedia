import MettapediaFourColor.LocalPortStages

/-!
# Projecting a physical tour back to guarded stages

Each single vertex exchange on the edge-deleted dual moves one
colour pair. Its restriction to the disk can consist of multiple
components. The old opening works before and after the exchange.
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

open RimWord

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

namespace Cycle

include sphere in
private theorem copies (c : Cycle D u d) (x : Model D u p n h)
    (ok : Vertex.Proper (exterior D n.fst n.snd) q) (e : Off u p q) :
    Stage D u d p q ∧ Stage D u d q p := by
  obtain ⟨i,rfl⟩ := c.onto n ((on_rim _).mpr x.site)
  have f := available sphere c x
  have eq : word D d p = word D d q :=
    funext fun l => e _ (outside sphere (c.mem l))
  have side (i j) (b : (disk D u).Adj i j) : p i + p j = q i + q j :=
    congrArg₂ (· + ·) (e i b.1) (e j b.2.1)
  have v : Vertex.Proper (disk D u) q := fun _ _ h => ok (disk_le x.site h)
  constructor
  · refine ⟨v,(0,1),by decide,fun i j h => by rw [side i j h],⟨0,?_⟩,i,f,eq ▸ f⟩
    rw [eq]
    exact fun _ => .inl rfl
  · refine ⟨x.proper,(0,1),by decide,fun i j h => by rw [side i j h],⟨0,?_⟩,i,eq ▸ f,f⟩
    rw [eq]
    exact fun _ => .inl rfl

include sphere in
private theorem project_route (g : Geometry G) (c : Cycle D u d) (at_n : left D n = u)
    (ok : Vertex.Proper (exterior D n.fst n.snd) p)
    (r : Vertex.Route (exterior D n.fst n.snd) p q) : Stages D u d p q := by
  obtain ⟨i,rfl⟩ := c.onto n ((on_rim _).mpr at_n)
  have free {y} (b : Vertex.Proper (exterior D (d i).fst (d i).snd) y) :
      freeAt (word D d y) i := by
    obtain ⟨o,s⟩ := project D sphere g (d i).adj b
    exact available sphere c ⟨c.mem i,o,_,s,fun _ _ => rfl⟩
  induction r with
  | refl => exact .refl
  | @tail v x k l ih =>
    obtain ⟨a,nz,y,rfl⟩ := l
    have b := Vertex.route_proper ok k
    have h := Vertex.flip_proper (r := y) (a := a) b
    refine ih.tail ⟨fun _ _ z => h (disk_le at_n z),a,nz,
      fun _ _ z => (Vertex.flip_at b (disk_le at_n z)).2,⟨bit a (v y),?_⟩,i,free b,free h⟩
    intro l
    unfold word Vertex.flip
    split
    next t =>
      refine .inr ⟨?_,rfl⟩
      rcases Vertex.two_colours t with e|e
      · rw [e]
      rw [e]
      exact (show ∀ x y : Ink, bit x (y+x) = bit x y by decide +kernel) _ _
    exact .inl rfl

include sphere in
theorem project_walk (g : Geometry G) (c : Cycle D u d) {l}
    (x : Model D u p n h) (y : Model D u q n l)
    (walk : Walk G n.fst n.snd h l) : Stages D u d p q := by
  obtain ⟨_,b,e⟩ := x.read
  obtain ⟨_,r,t⟩ := y.read
  have path := to_vertices sphere g x.opened b r walk
  exact ((project_route sphere g c x.site (b.proper x.opened) path).head
    (copies sphere c x (b.proper x.opened) e).1).tail (copies sphere c y (r.proper y.opened) t).2

include sphere in
theorem stages_iff (g : Geometry G) (c : Cycle D u d) (x : Model D u p m f)
    (y : Model D u q n h) :
    Tour D u (m,f) (n,h) ↔ Stages D u d p q := by
  constructor
  · have go {z : Station G} (w : Tour D u (m,f) z) :
        ∃ v, Model D u v z.1 z.2 ∧ Stages D u d p v := by
      induction w with
      | refl => exact ⟨p,x,.refl⟩
      | tail _ step ih =>
        obtain ⟨v,t,k⟩ := ih
        cases step with
        | across e => exact ⟨v,Slide.keep sphere t e,k⟩
        | @along i j l e =>
          have o := preserved t.opened (Relation.ReflTransGen.single e)
          obtain ⟨b,v⟩ := integrate D sphere g o
          have s : Model D u b i l := ⟨t.site,o,b,v,fun _ _ => rfl⟩
          exact ⟨b,s,k.trans (project_walk sphere g c t s (.single e))⟩
    intro w
    obtain ⟨_,v,k⟩ := go w
    exact k.trans (project_walk sphere g c v y .refl)
  intro w
  exact Here.arrive sphere (Here.following sphere g c ⟨_,_,x,.refl⟩ w) y

end Cycle

end
end FourColor.Augment.Local.Port.Dual
