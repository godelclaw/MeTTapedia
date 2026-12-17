import MettapediaFourColor.LocalCyclic

/-!
# Detecting an exchange from cyclic order

On a track the face bit changes when the dart is reversed. At a vertex,
the two track colours and the face bit both change between the two
outgoing track darts. Their sum is therefore a sign on vertices. All
four arms see the same face bit at the missing edge.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable

variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k x y u v : V}
  {a : Ink} {f : Sym2 V → Ink} {d : V → V → Ink}

def bit (a t : Ink) : F2 := if t = 0 ∨ t = a then 0 else 1

theorem bit_add (a b c : Ink) (nz : a ≠ 0) : bit a (b+c) = bit a b + bit a c :=
  (show ∀ a b c : Ink, a ≠ 0 → bit a (b+c) = bit a b + bit a c by decide +kernel) _ _ _ nz

theorem Sides.cross (nz : a ≠ 0) (s : Sides G R f d) (e : (tracks G f a).Adj i j) :
    bit a (d i j) ≠ bit a (d j i) := by
  intro b
  have t := (on_track e.1).mp e
  have z := bit_add a (d i j) (d j i) nz
  rw [s.edge e.1,b] at z
  simp [bit,t.1,t.2] at z

theorem Sides.sync (nz : a ≠ 0) (s : Sides G R f d) (e : G.Adj i j)
    (z : f s(i, j) = 0 ∨ f s(i, j) = a) : bit a (d i j) = bit a (d i (R i j)) := by
  rw [s.glue e]
  have t := bit_add a (d i j) (d j i) nz
  rw [s.edge e] at t
  have eq : bit a (f s(i,j)) = 0 := ite_eq_left z
  rw [eq] at t
  exact (show ∀ b c : F2, 0 = b+c → b = c by decide +kernel) _ _ t

def tip (R : V → V → V) (f : Sym2 V → Ink) (i j : V) := f s(i,R i j)

variable [Fintype V] [DecidableRel G.Adj]

theorem Rho.split (g : Geometry G) (r : Rho G R) (nz : a ≠ 0) (s : Sides G R f d)
    (b : Boundary G f 0) (e : (tracks G f a).Adj i j) (h : (tracks G f a).Adj i k)
    (n : j ≠ k) : bit a (d i j) ≠ bit a (d i k) := by
  obtain ⟨l,u,v,p⟩ := last_neighbor g e.1 h.1 n
  have il := (p l).mpr (.inr (.inl rfl))
  have C := b i j k l e.1 h.1 il n u.symm v.symm
  have L : f s(i,l) = 0 ∨ f s(i,l) = a := by
    obtain ⟨s,t⟩ := (on_track e.1).mp e
    obtain ⟨w,z⟩ := (on_track h.1).mp h
    exact (show ∀ a u v w : Ink, a ≠ 0 → u ≠ 0 → u ≠ a → v ≠ 0 → v ≠ a →
      u + (v+w) = 0 → w = 0 ∨ w = a by decide +kernel) _ _ _ _ nz s t w z C
  have t := s.cross nz e
  rw [← s.glue e.1] at t
  rcases ((p _).mp (r.near e.1)).resolve_left (r.away e.1) with m|m
  · have d := r.cycle e.1 il h.1 u.symm n v m
    rwa [m,s.sync nz il L,d.1] at t
  rwa [m] at t

theorem EqualArms.phase (g : Geometry G) (r : Rho G R) (s : Sides G R f d)
    (h : EqualArms G x y f a) :
    ∃ (q : V → F2) (c : Ink → F2), ContactSigns G f a q ∧
      (∀ u v : Ink, u ≠ 0 → u ≠ a → v ≠ 0 → v ≠ a → c u = c v → u = v) ∧
      ∀ i j, (tracks G f a).Adj i j → q i = bit a (d i j) + c (f s(i,j)) := by
  obtain ⟨b,inj⟩ := (show ∀ a : Ink, a ≠ 0 → ∃ b : Ink, ∀ u v : Ink,
    u ≠ 0 → u ≠ a → v ≠ 0 → v ≠ a →
      (if u = b then (1 : F2) else 0) = (if v = b then 1 else 0) → u = v
    by decide +kernel) a h.live
  let c := fun t => if t = b then (1 : F2) else 0
  have choose (i : V) : ∃ t, ∀ j, (tracks G f a).Adj i j →
      t = bit a (d i j) + c (f s(i,j)) := by
    by_cases non : ∃ j, (tracks G f a).Adj i j
    · obtain ⟨j,e⟩ := non
      refine ⟨bit a (d i j) + c (f s(i,j)),fun k l => ?_⟩
      by_cases n : j = k
      · rw [n]
      have out : ¬ (i = x ∨ i = y) := by
        rintro (rfl|rfl)
        · have u := (on_track e.1).mp e
          exact u.2 (h.left _ e.1 fun z => u.1 ((h.zero _ _ e.1).mpr (by rw [z])))
        have u := (on_track e.1).mp e
        exact u.2 (h.right _ e.1 fun z => u.1 ((h.toSingle.swap.zero _ _ e.1).mpr (by rw [z])))
      have u := (on_track e.1).mp e
      have v := (on_track l.1).mp l
      have diff : c (f s(i,j)) ≠ c (f s(i,k)) := fun z =>
        n (h.distinct g out e.1 l.1 (inj _ _ u.1 u.2 v.1 v.2 z))
      have t := r.split g h.live s (show Boundary G f 0 from h.sum) e l n
      exact (show ∀ a b c d : F2, a ≠ b → c ≠ d → a+c = b+d by decide +kernel) _ _ _ _ t diff
    exact ⟨0,fun j l => (non ⟨j,l⟩).elim⟩
  choose q use using choose
  refine ⟨q,c,?_,inj,use⟩
  intro i j e
  rw [use _ _ e,use _ _ e.symm,Sym2.eq_swap (a := j)]
  exact fun z => s.cross h.live e (add_right_cancel z)

theorem EqualArms.tip_track (g : Geometry G) (r : Rho G R) (h : EqualArms G x y f a)
    (xu : G.Adj x u) (uy : u ≠ y) : (tracks G f a).Adj u (R u x) := by
  have out := not_or.mpr ⟨xu.ne.symm,uy⟩
  have e := r.near xu.symm
  refine (on_track e).mpr ⟨h.nonzero out e,fun z => ?_⟩
  exact r.away xu.symm (h.distinct g out e xu.symm
    (by rw [Sym2.eq_swap (a := u) (b := x),z,h.left _ xu uy]))

theorem EqualArms.arm_bit (g : Geometry G) (r : Rho G R) (s : Sides G R f d)
    (h : EqualArms G x y f a) (xu : G.Adj x u) (uy : u ≠ y) :
    bit a (d u (R u x)) = bit a (d x y) := by
  rw [s.glue xu.symm]
  have step (i : V) (e : G.Adj x i) := s.sync h.live e
    (or_iff_not_imp_left.mpr fun w => h.left _ e (fun z => w ((h.zero _ _ e).mpr (by rw [z]))))
  have t := r.three g xu
  rcases list_three g xu (r.near xu) (r.near (r.near xu))
      (r.away xu).symm t.1.symm t.2.1.symm y h.edge with k|k|k
  · exact (uy k.symm).elim
  · rw [k]; exact step _ xu
  rw [k]
  exact (step _ xu).trans (step _ (r.near xu))

def Locked (G : SimpleGraph V) (R : V → V → V) :=
  ∀ ⦃x y f a⦄, EqualArms G x y f a →
    ∀ ⦃u v⦄, G.Adj x u → u ≠ y → G.Adj y v → v ≠ x → tip R f u x = tip R f v y

theorem EqualArms.align (g : Geometry G) (r : Rho G R) (s : Sides G R f d)
    (h : EqualArms G x y f a) (hard : ¬ Spare G)
    (xu : G.Adj x u) (uy : u ≠ y) (yv : G.Adj y v) (vx : v ≠ x) :
    tip R f u x = tip R f v y := by
  obtain ⟨q,c,sign,inj,eq⟩ := h.phase g r s
  have m := h.tip_track g r xu uy
  have n := h.rev.tip_track g r yv vx
  have j := (on_track m.1).mp m
  have k := (on_track n.1).mp n
  have b : q u = q v := Classical.byContradiction fun z => hard (h.spare g xu uy yv vx sign z)
  have link := s.sync h.live h.edge (.inl ((h.zero _ _ h.edge).mpr rfl))
  rw [s.glue h.edge] at link
  rw [eq _ _ m,eq _ _ n,h.arm_bit g r s xu uy,h.rev.arm_bit g r s yv vx,link] at b
  exact inj _ _ j.1 j.2 k.1 k.2 (add_left_cancel b)

end
end FourColor.Augment.Local
