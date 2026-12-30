import MettapediaFourColor.LocalPortMixedFanOpen

/-!
# Reading an uninterrupted arc of columns in one component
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

variable {P : Palette}

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)

/-- Only the contact disk at the left petal of each pair is needed
for propagation through the fan. -/
inductive Lane (G : SimpleGraph W) (h : W) :
    W → W → List (Tile W) → Prop
  | stop {l a : W} : Lane G h l a []
  | next {l a : W} {t : Tile W} {s : List (Tile W)} :
      G.Adj l t.u → G.Adj t.u t.v → G.Adj a t.x →
      Divides (erase G (· = t.u)) ![a, t.x, t.v, h, l] →
      Lane G h t.v t.h s → Lane G h l a (t::s)

variable {j b : W} {ts pre post : List (Tile W)} {k : Tile W}
  {F : W → Prop} {z0 : F2}

theorem Lane.level (e : Lane G h j b ts) (f : W → F2)
    (start : f j = z0) (flat : ∀ ⦃x y⦄, G.Adj x y →
        (x = j ∨ x ∈ sites ts) → y ∈ sites ts → f x = f y) :
    ∀ x ∈ sites ts, f x = z0 := by
  induction e with
  | stop => simp [sites]
  | @next l a i s u v _ _ _ ih =>
    have e₁ : f i.u = z0 := (flat u (.inl rfl) (.head _)).symm.trans start
    have e₂ : f i.v = z0 :=
      (flat v (.inr (.head _)) (.tail _ (.head _))).symm.trans e₁
    intro x mx
    simp only [sites,List.mem_cons] at mx
    rcases mx with rfl|rfl|mx
    · exact e₁
    · exact e₂
    refine ih e₂ ?_ _ mx
    intro y z yz my mz
    apply flat yz _ (.tail _ (.tail _ mz))
    rcases my with rfl|u
    · exact .inr (.tail _ (.head _))
    exact .inr (.tail _ (.tail _ u))

theorem Lane.run (lan : Lane G h j b (pre ++ k::post))
    (ok : ∀ i ∈ pre ++ k::post, ¬ F i.x ∧ ¬ F i.h ∧ G.Adj i.x i.h)
    (post_colour : ∀ i ∈ pre, p i.h = P.a)
    (side : ∀ i ∈ pre, p i.x = P.x)
    (fb : ¬ F b) (pb : p b = P.a) :
    (∀ i ∈ pre, (Vertex.chains (erase G F) p (P.a + P.x)).Reachable b i.x ∧
        (Vertex.chains (erase G F) p (P.a + P.x)).Reachable b i.h) ∧
    ∃ u v, ¬ F v ∧ p v = P.a ∧
      (Vertex.chains (erase G F) p (P.a + P.x)).Reachable b v ∧
      Divides (erase G (· = k.u)) ![v, k.x, k.v, h, u] ∧ Lane G h k.v k.h post := by
  induction pre generalizing j b with
  | nil =>
    cases lan with
    | next _ _ _ disk later =>
      exact ⟨by simp,j,b,fb,pb,.rfl,disk,later⟩
  | cons i pre ih =>
    cases lan with
    | next _ _ adj _ later =>
      obtain ⟨fa,fh,edge⟩ := ok i (.head _)
      have x := side i (.head _)
      have y := post_colour i (.head _)
      have ux : (Vertex.chains (erase G F) p (P.a + P.x)).Adj b i.x :=
        ⟨⟨fb,fa,adj⟩,by rw [pb,x]⟩
      have uy : (Vertex.chains (erase G F) p (P.a + P.x)).Adj i.h i.x :=
        ⟨⟨fh,fa,edge.symm⟩,by rw [y,x]⟩
      have link := ux.reachable.trans uy.symm.reachable
      obtain ⟨all,u,v,fv,pv,e,disk,tail⟩ := ih later (fun _ m => ok _ (.tail _ m))
        (fun _ m => post_colour _ (.tail _ m)) (fun _ m => side _ (.tail _ m)) fh y
      refine ⟨?_,u,v,fv,pv,link.trans e,disk,tail⟩
      intro z mz
      rcases List.mem_cons.mp mz with rfl|w
      · exact ⟨ux.reachable,link⟩
      exact ⟨link.trans (all z w).1,link.trans (all z w).2⟩

theorem Cap.run (c : Cap G h l a t (pre ++ k::post) r m)
    (lan : Lane G h t.v t.h (pre ++ k::post)) (b : Border P p l t (pre ++ k::post) r m)
    (side : ∀ i ∈ pre, p i.x = P.x) :
    let E := erase G (Hole h (t::(pre ++ k::post)))
    (∀ i ∈ t::pre, (Vertex.chains E p (P.a + P.x)).Reachable t.x i.x ∧
        (Vertex.chains E p (P.a + P.x)).Reachable t.x i.h) ∧
    ∃ u v, ¬ Hole h (t::(pre ++ k::post)) v ∧ p v = P.a ∧
      (Vertex.chains E p (P.a + P.x)).Reachable t.x v ∧
      Divides (erase G (· = k.u)) ![v, k.x, k.v, h, u] ∧ Lane G h k.v k.h post := by
  let E := erase G (Hole h (t::(pre ++ k::post)))
  have first : (Vertex.chains E p (P.a + P.x)).Adj t.h t.x :=
    ⟨(c.edge t (.head _)).symm,by rw [b.posts t (.head _),b.start]⟩
  obtain ⟨all,u,v,fv,pv,e,disk,tail⟩ := lan.run (F := Hole h (t::(pre ++ k::post)))
    (fun i mi => ⟨(c.layout.rim i (.tail _ mi)).1,(c.layout.rim i (.tail _ mi)).2,
      c.sides i (.tail _ mi)⟩)
    (fun i mi => b.posts i (.tail _ (List.mem_append_left _ mi))) side
    (c.layout.rim t (.head _)).2 (b.posts t (.head _))
  have link := first.symm.reachable
  refine ⟨?_,u,v,fv,pv,link.trans e,disk,tail⟩
  intro i mi
  rcases List.mem_cons.mp mi with rfl|w
  · exact ⟨.rfl,link⟩
  exact ⟨link.trans (all i w).1,link.trans (all i w).2⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride.Mixed
