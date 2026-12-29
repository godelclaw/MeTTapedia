import MettapediaFourColor.LocalPortPairedGraph

/-!
# A joint component forced by the failure of a single exchange

Use the colour at the left endpoint and any other colour avoided
by the hubs. If switching the component of the endpoint cannot
finish, the component contains the other endpoint and every side
vertex of that other colour.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Packs (spare avoids)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {I : W → Prop} {p q : W → Ink}
  {a b : W} {t : Tile W} {s : List (Tile W)} {c : Ink}

theorem Wiring.recolour (w : Wiring G I p a s b)
    (keep : ∀ t ∈ s, ∀ i, p i = p t.h → q i = q t.h) : Wiring G I q a s b := by
  induction w with
  | nil e => exact .nil e
  | @cons t s a b x _ ih =>
    refine .cons ⟨x.start,x.joined,x.hu,x.hv,x.xu,x.xv,x.hub,x.side,?_,?_⟩
      (ih (fun u m => keep u (.tail _ m)))
    · intro z e
      exact (x.left z e).imp_right fun h => h.imp_right fun k =>
        k.imp_right fun l => ⟨l.1,keep t (.head _) z l.2⟩
    · intro z e
      exact (x.right z e).imp_right fun h => h.imp_right fun k =>
        k.imp_right fun l => ⟨l.1,keep t (.head _) z l.2⟩

theorem flip_root (G : SimpleGraph W) (p : W → Ink) (a : W) (c : Ink) :
    Vertex.flip G p (p a+c) a a = c := by
  rw [Vertex.flip,ite_eq_left (SimpleGraph.Reachable.refl _)]
  exact (show ∀ x y : Ink, x+(x+y) = y by decide +kernel) _ _

theorem flip_off (e : p a ≠ p b) (f : c ≠ p b) :
    Vertex.flip G p (p a+c) a b = p b := by
  refine ite_eq_right fun h => ?_
  rcases Vertex.two_colours h with h|h
  · exact e h.symm
  rw [← flip_root G p a c,Vertex.flip,ite_eq_left (SimpleGraph.Reachable.refl _)] at f
  exact f h.symm

local notation "E" => (fun i => i ∈ sites s)
local notation "J" => (erase G E)

/-- The same exterior component includes all the indicated vertices.
No distinctness of the guard colours is required. -/
theorem linked (w : Wiring G E p a s b) (d : (sites s).Nodup)
    (l : a ∉ sites s) (r : b ∉ sites s) (proper : Vertex.Proper J p)
    (other : p a ≠ c) (avoids : ∀ t ∈ s, c ≠ p t.h)
    (failed : ∀ q, (q = p ∨ Vertex.Step J p q) →
      ∀ z, Agrees E q z → ¬ Vertex.Proper G z) :
    p a = p b ∧ (∀ t ∈ s, Free (guards p t) (p a)) ∧
      (Vertex.chains J p (p a+c)).Reachable a b ∧
        ∀ t ∈ s, p t.x = c → (Vertex.chains J p (p a+c)).Reachable a t.x := by
  have blocked (q) (route : q = p ∨ Vertex.Step J p q)
      (ex : Vertex.Proper J q) (wq : Wiring G E q a s b) :
      q a = q b ∧ ∀ t ∈ s, Free (guards q t) (q a) := by
    have no : ¬ Pass (q a) (s.map (guards q)) (q b) := by
      intro yes
      obtain ⟨z,agree,all,_⟩ := fill wq d l r ex yes
      exact failed q route z agree all
    exact ⟨Classical.byContradiction fun e => no (.inl e),fun t m =>
      ⟨fun h => no (.inr ⟨_,List.mem_map_of_mem (f := guards q) m,.inl h⟩),
       fun h => no (.inr ⟨_,List.mem_map_of_mem (f := guards q) m,.inr h⟩)⟩⟩
  obtain ⟨same,free⟩ := blocked p (.inl rfl) proper w
  let q := Vertex.flip J p (p a+c) a
  have step : Vertex.Step J p q := ⟨_,(show ∀ x y : Ink, x ≠ y → x+y ≠ 0 by
    decide +kernel) _ _ other,a,rfl⟩
  have wq : Wiring G E q a s b := by
    refine w.recolour ?_
    intro t m i e
    have u : p a ≠ p t.h := (free t m).1
    have v := avoids t m
    exact (flip_off (G := J) (b := i) (e.symm ▸ u) (e.symm ▸ v)).trans
      (e.trans (flip_off (G := J) u v).symm)
  obtain ⟨new,dis⟩ := blocked q (.inr step) (Vertex.flip_proper proper) wq
  have z : q a = c := flip_root J p a c
  refine ⟨same,free,?_,?_⟩
  · by_contra miss
    have no : q b = p b := ite_eq_right miss
    exact other (same.trans (no.symm.trans (new.symm.trans z)))
  intro t m h
  by_contra miss
  have no : q t.x = p t.x := ite_eq_right miss
  exact (dis t m).2 (z.trans (h.symm.trans no.symm))

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired
