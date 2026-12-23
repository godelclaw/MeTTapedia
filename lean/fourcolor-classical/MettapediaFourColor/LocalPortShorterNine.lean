import MettapediaFourColor.LocalPortProjectTurn
import MettapediaFourColor.LocalPortProlong
import MettapediaFourColor.LocalPortNine
import MettapediaFourColor.LocalPortWindowName

/-!
# Running the three-gap rule on an expanded rim

Insert sites only for the computation of which gap to use. The
original graph carries every exchange. An extra site can cause a
turn to project to the identity, and forgetting the extra sites
cannot destroy a colour's availability away from site zero.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {a : Ink}
  {k : ℕ} [NeZero k] {z : Fin k → W} {i j l r : Fin k}


abbrev Away (w : Word k) :=
  ∃ x : Ink, x ≠ w 0 ∧ ∀ i, w i = x → ∀ j, w j = x → i = j

namespace Nine

variable [Finite W] (d : PlanarCuts H z) (b : Insertion k 9)
include d

theorem advance {P : Nine.W → Prop} (ok : Vertex.Proper H p)
    {w : Nine.W} (read : w ∘ b.pos = p ∘ z)
    (close : ∀ u, free u → P u) (move : step P w) :
    ∃ r v, Vertex.Route H p r ∧ v ∘ b.pos = r ∘ z ∧ P v := by
  rcases move with stop|⟨a,nz,i,_,turn,go⟩
  · exact ⟨_,_,.refl,read,close _ stop⟩
  obtain ⟨j,rev,other,q,path,e⟩ := b.oriented d ok read nz turn
  exact ⟨q,_,path,e,go j rev other⟩

theorem shorter (ok : Vertex.Proper H p)
    {w : Nine.W} (read : w ∘ b.pos = p ∘ z) (win : good w) :
    ∃ r, Vertex.Route H p r ∧ Away (r ∘ z) := by
  obtain ⟨t,u,ht,eu,st⟩ :=
    advance d b ok read (P := step (step free)) (fun _ => Or.inl) win
  have pt := Vertex.route_proper ok ht
  obtain ⟨v,y,hv,ey,sv⟩ := advance d b pt eu (P := step free) (fun _ => Or.inl) st
  obtain ⟨r,l,hr,el,a,off,once⟩ := advance d b (Vertex.route_proper pt hv) ey
    (P := free) (fun _ e => e) sv
  refine ⟨r,(ht.trans hv).trans hr,?_⟩
  rw [← el]
  refine ⟨a,by simpa only [Function.comp_apply,b.first] using off,?_⟩
  exact fun i hi j hj => b.mono.injective (once _ hi _ hj)

theorem project (ok : Vertex.Proper H p)
    (keep : b.pos 1 = 1) {s : Fin 5 → Fin k} (left : s 0 = 0) (next : s 1 = 1)
    (slots : ∀ i j, b.pos i = five j → ∃ t, s t = i)
    {x : Ink} (miss : ∀ i, (p ∘ z) (s i) ≠ x) :
    ∃ r, Vertex.Route H p r ∧ Away (r ∘ z) := by
  obtain ⟨q,h,a,t,y⟩ := d.name_missing ok left next miss
  have pq := Vertex.route_proper ok h
  obtain ⟨w,proper,read,res⟩ := b.prolong_avoiding Eight.C (q ∘ z) (fun i => pq (d.rim i))
  have start := congrFun read 0
  have second := congrFun read 1
  simp only [Function.comp_apply,b.first,keep] at start second
  have spare (i) : w (five i) ≠ Eight.C := by
    intro used
    obtain ⟨j,e,r⟩ := (res _).mp used
    obtain ⟨u,rfl⟩ := slots j i r
    exact y u e
  obtain ⟨r,path,e⟩ := shorter d b pq read
    (reach proper (start.trans a) (second.trans t) spare)
  exact ⟨r,h.trans path,e⟩

omit d in
theorem escape {z' : I → W} (disk : PlanarCuts H z') (ok : Vertex.Proper H p)
    {x : Ink} (miss : ∀ i, (p ∘ z') (five i) ≠ x) :
    ∃ r, Vertex.Route H p r ∧ free (r ∘ z') := by
  let idn : Insertion 9 9 := ⟨id,id,fun _ _ => Iff.rfl,fun _ => rfl⟩
  exact project disk idn ok rfl rfl rfl (fun i j h => ⟨j,h.symm⟩) miss

end Nine


end
end FourColor.Augment.Local.Port.Dual
