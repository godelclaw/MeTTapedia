import MettapediaFourColor.LocalPortMixedFanArc

/-!
# Why an exchange stops at the first side of a different colour
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {W : Type} {G E : SimpleGraph W} {p q : W → Ink}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W}

variable {P : Palette} {pre post : List (Tile W)} {k : Tile W}

local notation "S" => (pre ++ k::post)
local notation "I" => (Hole h (t::S))
local notation "J" => (erase G I)

theorem sites_add (s z : List (Tile W)) : sites (s ++ z) = sites s ++ sites z := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [List.cons_append,sites,ih]

theorem Cap.later (c : Cap G h l a t S r m)
    (b : Border P p l t S r m) (side : p k.x = P.y)
    (join : Joined J p P l r k.x)
    {u v : W} (fv : ¬ I v) (pv : p v = P.a)
    (front : (Vertex.chains J p (P.a + P.x)).Reachable t.x v)
    (disk : Divides (erase G (· = k.u)) ![v, k.x, k.v, h, u])
    (lane : Lane G h k.v k.h post) :
    ∀ i ∈ k::post, ¬ (Vertex.chains J p (P.a + P.x)).Reachable t.x i.h := by
  let f (z) := if z = h then P.y else if I z then P.a else p z
  have keep : Agrees I p f := by
    intro z out
    simp [f,show z ≠ h from fun e => out (.inl e),out]
  have sub (i) (mi : i ∈ k::post) : i ∈ t::S := .tail _ (List.mem_append_right _ mi)
  have insideSites (i) (mi : i ∈ sites (k::post)) : i ∈ sites (t::S) := by
    rw [sites,sites_add]
    exact .tail _ (.tail _ (List.mem_append_right _ mi))
  have uk : I k.u := .inr (insideSites _ (.head _))
  have out {z} (e : ¬ I z) : z ≠ k.u := fun h => e (h.symm ▸ uk)
  have nn : h ≠ k.u := fun e => c.layout.fresh (e.symm ▸ insideSites _ (.head _))
  have ck : f k.x = P.y :=
    (keep _ (c.layout.rim k (sub _ (.head _))).1).trans side
  have cv := (keep v fv).trans pv
  have diff : bit (P.a + P.x) (f v) ≠ bit (P.a + P.x) (f k.x) := by
    rw [cv,ck]
    exact different P.ax P.ay P.xy
  obtain ⟨z,flat,sep⟩ := barrier disk diff
  have cap : z k.x = z h := by
    have finish (i) (free : ¬ I i) (edge : G.Adj h i) (name : p i = P.l)
        (walk : (Vertex.chains J p (P.l + P.y)).Reachable k.x i) : z k.x = z h := by
      rw [← P.next_axis] at walk
      refine (flat.follow (extend_path uk keep walk)).trans (flat ⟨out free,nn,edge.symm⟩ ?_)
      rw [P.next_axis,keep i free,name,show f h = P.y by simp [f]]
      exact together
    rcases join with e|e
    · exact finish l c.layout.left c.left b.left e
    exact finish r c.layout.right c.right b.right e
  have nd : k.u ∉ k.v :: sites post := by
    have nd := c.layout.simple
    simp only [sites,sites_add,List.nodup_cons,List.nodup_append] at nd
    exact nd.2.2.2.1.1
  have vacant (i) (mi : i ∈ k.v :: sites post) : i ≠ k.u ∧ f i = P.a := by
    have inside := insideSites i (.tail _ mi)
    have ne : i ≠ h := fun e => c.layout.fresh (e ▸ inside)
    exact ⟨fun e => nd (e ▸ mi),by simp [f,ne,show I i from .inr inside]⟩
  have along : ∀ i ∈ k.v :: sites post, z i = z k.v := by
    have later := lane.level z (z0 := z k.v) rfl (by
      intro i j ij ei ej
      obtain ⟨n₁,c₁⟩ := vacant i (List.mem_cons.mpr ei)
      obtain ⟨n₂,c₂⟩ := vacant j (.tail _ ej)
      exact flat ⟨n₁,n₂,ij⟩ (by rw [c₁,c₂]))
    intro i mi
    rcases List.mem_cons.mp mi with rfl|e
    · rfl
    exact later _ e
  intro i mi walk
  have ev : i.v ∈ k.v :: sites post := by
    rcases List.mem_cons.mp mi with rfl|e
    · exact .head _
    exact .tail _ (member e).2
  have back := (c.layout.rim _ (sub i mi)).2
  have zv : z v = z i.h :=
    flat.follow (extend_path uk keep (front.symm.trans walk))
  have sideEdge : z i.h = z i.v :=
    flat ⟨out back,(vacant i.v ev).1,(c.even i (sub i mi)).2.symm⟩
      (by rw [keep _ back,b.posts _ (sub i mi),(vacant i.v ev).2])
  exact (sep (zv.trans (sideEdge.trans (along i.v ev)))).1 cap

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
