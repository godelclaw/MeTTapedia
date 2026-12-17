import MettapediaFourColor.LocalClockSplit

/-!
The actual step at a pentagon. On the open disk the old second
register is complemented except on one whole component. The centre
is kept at zero. The only fault moves to the next diagonal position.
-/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y : V}
  {d : V → V → Ink}

def tick (G : SimpleGraph V) (R : V → V → V) (i j k l m : V)
    (d : V → V → Ink) (x y : V) : Ink :=
  ((d x y).2 + (if hub i j k l m x y ∨ island G R d l k x y then 0 else 1), (d x y).1)

theorem zero_rule (h : Paint G R i j k l m d) (off : ¬hub i j k l m x y)
    (z : (d x y).1 = 0) : (tick G R i j k l m d x y).1 = (d x y).2 + 1 := by
  have n : ¬island G R d l k x y := fun t => by simpa [z] using keepO h t
  simp [tick,off,n]

theorem exterior (h : Paint G R i j k l m d) (e : G.Adj x y)
    (a : ¬hub i j k l m x y) (b : ¬hub i j k l m y x)
    (eq : tick G R i j k l m d x y = tick G R i j k l m d y x) : False := by
  have t : (d x y).1 = (d y x).1 := congrArg Prod.snd eq
  have v : island G R d l k x y ↔ island G R d l k y x := by
    by_cases q : (d x y).1 = 1
    · exact (closed G R d l k).step e q (t.symm.trans q)
    exact iff_of_false (fun z => q (keepO h z)) (fun z => q (t.trans (keepO h z)))
  have w := congrArg Prod.fst eq
  simp only [tick,a,b,false_or,v] at w
  have z := h.sound e (Prod.ext t (add_right_cancel w))
  rcases Sym2.eq_iff.mp z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
  exact b (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))

theorem off_gap (r : Rho G R) (p : Rim G R i j k l m) : ¬hub i j k l m m l := by
  rintro (a|a|a|a|a)
  · exact p.mi.ne a.1
  · exact (p.step.step.step.step.ik r) a.1
  · exact (p.step.step.ik r).symm a.1
  · exact p.lm.ne.symm a.1
  exact (p.step.step.step.ik r) a.2

theorem advance (r : Rho G R) (p : Rim G R i j k l m) (h : Paint G R i j k l m d)
    (n : ¬island G R d l k i m ∧ ¬island G R d l k j i) :
    Paint G R l m i j k (tick G R i j k l m d) := by
  let w := tick G R i j k l m d
  have centre (x y : V) (t : hub i j k l m x y) : w x y = 0 := by
    simp [w,tick,t,h.centre t]
  have hand (x y : V) (a : d x y ≠ 0) : ¬hub i j k l m x y := fun b => a (h.centre b)
  have short : island G R d l k l k := fun _ _ z => z
  have a : w k j = 0 := by
    have t : ¬island G R d l k k j := fun b =>
      (by simpa [h.jk] using keepO h b)
    have z := hand k j (by rw [h.jk]; decide)
    simp only [w,tick,z,t,or_self,ite_false,h.jk]
    rfl
  have b : w l k = (1,1) := by simp [w,tick,short,h.kl]
  have c : w m l = (1,0) := by
    have t : ¬island G R d l k m l := fun b => by simpa [h.gap] using keepO h b
    simp [w,tick,off_gap r p,t,h.gap]
  have e : w i m = (0,1) := by
    have z := hand i m (by rw [h.mi]; decide)
    simp only [w,tick,z,n.1,or_self,ite_false,h.mi]
    rfl
  have f : w j i = (1,1) := by
    have z := hand j i (by rw [h.ij]; decide)
    simp [w,tick,z,n.2,h.ij]
  have inside (x y : V) (t : hub i j k l m x y) (eq : w x y = w y x) :
      s(x,y) = s(j,k) := by
    have q := (centre x y t).symm.trans eq
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim ((by decide : (0 : Ink) ≠ (1,1)) (q.trans f))
    · rfl
    · exact False.elim ((by decide : (0 : Ink) ≠ (1,1)) (q.trans b))
    · exact False.elim ((by decide : (0 : Ink) ≠ (1,0)) (q.trans c))
    exact False.elim ((by decide : (0 : Ink) ≠ (0,1)) (q.trans e))
  refine ⟨?_,fun _ _ t => centre _ _ (hub_turn.mp t),a,b,c,e,f,?_⟩
  · intro x y g
    simp only [tick,h.glue g,hub_next r p g,(closed G R d l k).glue g]
  intro x y g eq
  by_cases u : hub i j k l m x y
  · exact inside _ _ u eq
  by_cases v : hub i j k l m y x
  · rw [Sym2.eq_swap]; exact inside _ _ v eq.symm
  exact (exterior h g u v eq).elim

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  (D : Data G) (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem turn (g : Geometry G) (p : Rim G (around D) i j k l m)
    (h : Paint G (around D) i j k l m d) (nt : ¬TaitColorable G) :
    Paint G (around D) l m i j k (tick G (around D) i j k l m d) :=
  advance (around_rho D sphere g) p h (separate D sphere g p h nt)

end
end FourColor.Augment.Local.Clock
