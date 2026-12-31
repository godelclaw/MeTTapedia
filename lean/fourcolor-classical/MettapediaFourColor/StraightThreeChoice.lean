import MettapediaFourColor.StraightThreeAccess

/-!
# Choosing high neighbours for three adjacent pentagons

A seven has one unit to offer. A higher vertex may pay twice.
A common neighbour of all three pentagons would give a four-clique,
which is impossible in the reduced triangulation.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}

def Offers (G : SimpleGraph W) [G.LocallyFinite] (p h : W) :=
  G.Adj p h ∧ 7 ≤ G.degree h

def Space (G : SimpleGraph W) [G.LocallyFinite] (h k : W) :=
  h ≠ k ∨ 8 ≤ G.degree h

def Select (G : SimpleGraph W) [G.LocallyFinite] (p a b : W) :=
  ∃ x y z, Offers G p x ∧ Offers G a y ∧ Offers G b z ∧
    Space G x y ∧ Space G y z ∧ Space G z x

def Selection (G : SimpleGraph W) [G.LocallyFinite] : Prop :=
  ∀ ⦃p a b⦄, G.degree p = 5 → G.degree a = 5 → G.degree b = 5 →
    G.Adj p a → G.Adj p b → G.Adj a b → Select G p a b

omit [Finite W] in
theorem Select.rotate (u : Select G p a b) : Select G a b p := by
  obtain ⟨x,y,z,j,k,l,r,s,t⟩ := u
  exact ⟨y,z,x,k,l,j,s,t,r⟩

omit [Finite W] in
theorem forced (dp : G.degree p = 5) (m : Offers G p h)
    (only : ∀ t, Offers G p t → t = h) : station G p = soleFive := by
  refine sole_iff.mpr ⟨dp,⟨h,m⟩,?_⟩
  rintro ⟨i,j,ne,r,s,t,u⟩
  exact ne ((only i ⟨r,s⟩).trans (only j ⟨t,u⟩).symm)

omit [Finite W] in
theorem pay_two (one : Unique G)
    (da : G.degree a = 5) (db : G.degree b = 5) (ab : G.Adj a b)
    (ta : Touch G a) (tb : Touch G b) :
    ∃ h k, Offers G a h ∧ Offers G b k ∧ Space G h k := by
  obtain ⟨h,ah⟩ := ta
  obtain ⟨k,bk⟩ := tb
  by_contra fail
  have eq : h = k := by
    by_contra ne
    exact fail ⟨h,k,ah,bk,.inl ne⟩
  subst k
  have deg : G.degree h = 7 := le_antisymm (by
    by_contra! more
    exact fail ⟨h,h,ah,bk,.inr more⟩) ah.2
  apply ab.ne
  apply one deg ah.1.symm bk.1.symm
  · exact forced da ah (fun i r => by
      by_contra ne
      exact fail ⟨_,_,r,bk,.inl ne⟩)
  exact forced db bk (fun j r => by
    by_contra ne
    exact fail ⟨_,_,ah,r,.inl (Ne.symm ne)⟩)

variable (safe : PairChecks R) (nt : ¬SoleTurn G) (closed : ClosedFree R)
  (one : Unique G)

include geo safe nt closed one

theorem choose_joint (dp : G.degree p = 5) (da : G.degree a = 5) (db : G.degree b = 5)
    (pa : G.Adj p a) (pb : G.Adj p b) (ab : G.Adj a b)
    (joint : JointAt G p) : Select G p a b := by
  have ca : Touch G a := safe.cov dp pa (by omega)
  have cb : Touch G b := safe.cov dp pb (by omega)
  obtain ⟨h,k,ah,bk,hk⟩ := pay_two one da db ab ca cb
  by_contra fail
  have limited (v : W) (pv : Offers G p v) : v = h ∨ v = k := by
    by_contra! ne
    exact fail ⟨_,_,_,pv,ah,bk,.inl ne.1,hk,.inl (Ne.symm ne.2)⟩
  obtain ⟨i,j,ne,pi,di,pj,dj⟩ := joint
  have both : Offers G p h ∧ Offers G p k := by
    rcases limited i ⟨pi,di⟩ with rfl|rfl <;> rcases limited j ⟨pj,dj⟩ with rfl|rfl
    · contradiction
    · exact ⟨⟨pi,di⟩,pj,dj⟩
    · exact ⟨⟨pj,dj⟩,pi,di⟩
    · contradiction
  obtain ⟨ph,pk⟩ := both
  have diff : h ≠ k := fun eq => ne (by
    have := limited i ⟨pi,di⟩
    have := limited j ⟨pj,dj⟩
    grind)
  have dh : G.degree h = 7 := by
    by_contra nd
    exact fail ⟨_,_,_,ph,ah,bk,.inr (by have := ph.2; omega),hk,.inl diff.symm⟩
  have dk : G.degree k = 7 := by
    by_contra nd
    exact fail ⟨_,_,_,pk,ah,bk,.inl diff.symm,hk,.inr (by have := pk.2; omega)⟩
  have ua : station G a = soleFive := by
    apply forced da ah
    intro v av
    by_contra e
    have vk : v ≠ k := fun eq =>
      no_four geo dp pa pb ab pk.1 (eq ▸ av.1) bk.1
    exact fail ⟨_,_,_,ph,av,bk,.inl (Ne.symm e),.inl vk,.inl diff.symm⟩
  have ub : station G b = soleFive := by
    apply forced db bk
    intro v bv
    by_contra e
    have vh : v ≠ h := fun eq =>
      no_four geo dp pa pb ab ph.1 ah.1 (eq ▸ bv.1)
    exact fail ⟨_,_,_,pk,ah,bv,.inl diff.symm,.inl vh.symm,.inl e⟩
  rcases geo.triangle_facial _ _ _ pa ab pb.symm with t|t
  · obtain ⟨v,pv,dv,kv,hv⟩ :=
      high_arc geo safe nt closed dp ub ua dk dh t pk.1 ph.1 bk.1 ah.1
    exact fail ⟨_,_,_,⟨pv,dv⟩,ah,bk,.inl hv.ne.symm,hk,.inl kv.ne⟩
  obtain ⟨v,pv,dv,hv,kv⟩ :=
    high_arc geo safe nt closed dp ua ub dh dk t ph.1 pk.1 ah.1 bk.1
  exact fail ⟨_,_,_,⟨pv,dv⟩,ah,bk,.inl hv.ne.symm,hk,.inl kv.ne⟩

theorem select_three : Selection G := by
  intro p a b dp da db pa pb ab
  by_cases hp : JointAt G p
  · exact choose_joint geo safe nt closed one dp da db pa pb ab hp
  by_cases ha : JointAt G a
  · exact (choose_joint geo safe nt closed one da db dp ab pa.symm pb.symm ha).rotate.rotate
  by_cases hb : JointAt G b
  · exact (choose_joint geo safe nt closed one db dp da pb.symm ab.symm pa hb).rotate
  have tp : Touch G p := safe.cov da pa.symm (by omega)
  have ta : Touch G a := safe.cov db ab.symm (by omega)
  have tb : Touch G b := safe.cov dp pb (by omega)
  have sp := sole_iff.mpr ⟨dp,tp,hp⟩
  have sa := sole_iff.mpr ⟨da,ta,ha⟩
  have sb := sole_iff.mpr ⟨db,tb,hb⟩
  obtain ⟨x,px,dx⟩ := tp
  obtain ⟨y,ay,dy⟩ := ta
  obtain ⟨z,bz,dz⟩ := tb
  refine ⟨x,y,z,⟨px,dx⟩,⟨ay,dy⟩,⟨bz,dz⟩,?_,?_,?_⟩
  · by_cases eq : x = y
    · subst y
      exact .inr (by by_contra! low; exact pa.ne (one (by omega) px.symm ay.symm sp sa))
    exact .inl eq
  · by_cases eq : y = z
    · subst z
      exact .inr (by by_contra! low; exact ab.ne (one (by omega) ay.symm bz.symm sa sb))
    exact .inl eq
  by_cases eq : z = x
  · subst z
    exact .inr (by by_contra! low; exact pb.ne (one (by omega) px.symm bz.symm sp sb))
  exact .inl eq

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
