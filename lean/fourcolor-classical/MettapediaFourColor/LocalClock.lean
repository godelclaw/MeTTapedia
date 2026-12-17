import MettapediaFourColor.LocalPivotMove

/-!
# The clock on a pentagonal face

Use two consecutive bits on every face, read on its directed edges.
The first bit is the current one. The second remembers the previous
one. The centre has colour 00. In rim order starting with lm the
five exterior colours are 00, 11, 10, 01, 11. Only lm is improper.
-/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y : V}
  {d : V → V → Ink}

def hub (i j k l m x y : V) :=
  x = i ∧ y = j ∨ x = j ∧ y = k ∨ x = k ∧ y = l ∨
    x = l ∧ y = m ∨ x = m ∧ y = i

theorem hub_turn : hub l m i j k x y ↔ hub i j k l m x y := by unfold hub; tauto

theorem hub_next
    (r : Rho G R) (p : Rim G R i j k l m)
    (xy : G.Adj x y) :
    hub i j k l m x (R x y) ↔ hub i j k l m y x := by
  constructor
  · have inj (a : V) (b : G.Adj x a) (e : R x y = R x a) : y = a := by
      by_contra n
      rcases eq_or_ne (R x y) a with g|g
      · exact r.away b (e.symm.trans g)
      exact r.away xy (e.trans (r.cycle xy (r.near xy) b (r.away xy).symm n g rfl).2)
    rintro (⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩)
    · exact .inr (.inr (.inr (.inr ⟨inj m p.mi.symm (t.trans p.ri.symm),rfl⟩)))
    · exact .inl ⟨inj i p.ij.symm (t.trans p.rj.symm),rfl⟩
    · exact .inr (.inl ⟨inj j p.jk.symm (t.trans p.rk.symm),rfl⟩)
    · exact .inr (.inr (.inl ⟨inj k p.kl.symm (t.trans p.rl.symm),rfl⟩))
    exact .inr (.inr (.inr (.inl ⟨inj l p.lm.symm (t.trans p.rm.symm),rfl⟩)))
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨rfl,p.rj⟩)
  · exact .inr (.inr (.inl ⟨rfl,p.rk⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl,p.rl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨rfl,p.rm⟩)))
  exact .inl ⟨rfl,p.ri⟩

structure Paint (G : SimpleGraph V) (R : V → V → V) (i j k l m : V)
    (d : V → V → Ink) : Prop where
  glue : ∀ ⦃x y⦄, G.Adj x y → d x (R x y) = d y x
  centre : ∀ ⦃x y⦄, hub i j k l m x y → d x y = 0
  gap : d m l = 0
  mi : d i m = (1,1)
  ij : d j i = (1,0)
  jk : d k j = (0,1)
  kl : d l k = (1,1)
  sound : ∀ ⦃x y⦄, G.Adj x y → d x y = d y x → s(x,y) = s(l,m)

def diff (d : V → V → Ink) : Sym2 V → Ink :=
  Sym2.lift ⟨fun i j => d i j + d j i,fun _ _ => add_comm _ _⟩

theorem delta (d : V → V → Ink) (i j) : diff d s(i,j) = d i j + d j i := rfl

theorem Paint.single [Fintype V] [DecidableRel G.Adj] (g : Geometry G)
    (r : Rho G R) (p : Rim G R i j k l m)
    (b : Paint G R i j k l m d) : Single G l m (diff d) := by
  refine ⟨p.lm,?_,?_⟩
  · intro x y e
    refine ⟨fun t => b.sound e ((ink_zero _ _).mp t),fun h => ?_⟩
    rw [h,delta,b.centre (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))),b.gap,zero_add]
  intro x a b' c e f h ab ac bc
  have one (u v w : V) (u₁ : G.Adj x u) (v₁ : G.Adj x v) (w₁ : G.Adj x w)
      (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (eq : R x u = v) :
      diff d s(x,u) + (diff d s(x,v) + diff d s(x,w)) = 0 := by
    obtain ⟨l₁,l₂⟩ := r.cycle u₁ v₁ w₁ uv uw vw eq
    rw [delta,delta,delta,← b.glue u₁,← b.glue v₁,← b.glue w₁,eq,l₁,l₂]
    exact (show ∀ x y z : Ink, x+y+(y+z+(z+x)) = 0 by decide +kernel) _ _ _
  rcases eq_or_ne (R x a) b' with t|t
  · exact one _ _ _ e f h ab ac bc t
  have t' := ((list_three g e f h ab ac bc _ (r.near e)).resolve_left (r.away e)).resolve_left t
  rw [add_comm (diff d s(x,b'))]
  exact one _ _ _ e h f ac ab bc.symm t'

end
end FourColor.Augment.Local.Clock
