import MettapediaFourColor.LocalPortRoutes

/-!
# One exchange or one path

At a stalled opening fix a nonzero difference a. In the dual, follow
edges of difference a. If the ends of the missing diagonal communicate,
their equality is preserved under all exchanges fixing a. Otherwise
changing the vertex component at one end separates them. Only one
edge component is needed to finish, the one at either active left arm.
-/
namespace FourColor.Augment.Local.Port
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
open FourColor.Augment.Local.Port.Dual
variable {V : Type} {G : SimpleGraph V} {x y u v : V} {f h : Sym2 V → Ink} {a : Ink}

theorem FixedWalk.strand_eq (w : FixedWalk G x y a f h) :
    strand G x y h a = strand G x y f a := by
  induction w with
  | refl => rfl
  | tail _ z ih =>
    obtain ⟨_,c⟩ := z
    exact c.same_strand.trans ih

theorem FixedWalk.equal (w : FixedWalk G x y a f h) (s : f s(x, u) = f s(x, v))
    (xu : G.Adj x u) (xv : G.Adj x v) (yu : y ≠ u) (yv : y ≠ v)
    (pair : f s(x, u) ≠ a → (strand G x y f a).Reachable u v) :
    h s(x, u) = h s(x, v) := by
  by_cases z : f s(x,u) = a
  · have keep (i) (xi : G.Adj x i) (yi : y ≠ i) (t : f s(x,i) = a) : h s(x,i) = a := by
      induction w with
      | refl => exact t
      | tail _ step ih =>
        obtain ⟨_,c⟩ := step
        simp [c.arm xi yi,ih,exchangeInk]
    exact (keep u xu yu z).trans (keep v xv yv (s.symm.trans z)).symm
  have back := pair z
  induction w with
  | refl => exact s
  | @tail p q w step ih =>
    obtain ⟨r,c⟩ := step
    have eq : (strand G x y f a).Reachable r u ↔ (strand G x y f a).Reachable r v :=
      ⟨fun h => h.trans back,fun h => h.trans back.symm⟩
    rw [c.arm xu yu,c.arm xv yv,FixedWalk.strand_eq w,ih,eq]

theorem constant_on_chain {W : Type} {H : SimpleGraph W} {p q : W → Ink} {i j : W}
    (same : ∀ ⦃k l⦄, H.Adj k l → (p k + p l = a ↔ q k + q l = a))
    (w : (Vertex.chains H p a).Reachable i j) :
    p i + q i = p j + q j := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => rfl
  | tail _ z ih =>
    exact ih.trans (Clock.fluctuation _ _ _ _ (z.2.trans ((same z.1).mp z.2).symm))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {D : Data G}
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) {p : Face D → Ink}

omit [DecidableEq V] in
theorem turn_test (g : Geometry G) (s : Single G x y f) (nz : a ≠ 0)
    (xu : G.Adj x u) (xv : G.Adj x v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v) :
    Single G x y (turn G x y f a u) ↔ ∀ h, FixedWalk G x y a f h → Single G x y h := by
  classical
  have o := entry s
  have c := turn_change o nz (show Interior x y u from ⟨xu.ne.symm,yu.symm⟩)
  have eq := s.same g xu yu.symm xv yv.symm
  refine ⟨fun t h w => ?_,fun k => k _ (.single ⟨u,c⟩)⟩
  have pair (act : f s(x,u) ≠ a) : (strand G x y f a).Reachable u v := by
    have z := t.same g xu yu.symm xv yv.symm
    by_contra no
    rw [c.arm xu yu,c.arm xv yv,← eq,ite_eq_left (.refl _),ite_eq_right no] at z
    exact (show ∀ a b : Ink, a ≠ 0 → b ≠ 0 → b ≠ a → exchangeInk a b ≠ b
      by decide +kernel) _ _ nz (s.arm xu yu.symm) act z
  have j := preserved o w.walk
  exact (j.stalled g).mp (Classical.byContradiction fun z =>
    (j.split g xu xv yu yv uv).mp z (w.equal eq xu xv yu yv pair))

include sphere in
theorem chain_iff (g : Geometry G) (s : Single G x y f) (b : Reads D x y p f)
    (nz : a ≠ 0) :
    let d : G.Dart := ⟨(x,y),s.edge⟩
    (Vertex.chains (exterior D x y) p a).Reachable (left D d) (left D d.symm) ↔
      ∀ h, FixedWalk G x y a f h → Single G x y h := by
  intro d
  classical
  have o := entry s
  have eq := (b.stalled o g).mpr s
  constructor
  · intro path h w
    have t := preserved o w.walk
    obtain ⟨q,c⟩ := integrate D sphere g t
    have z := constant_on_chain ((support_iff sphere o t b c).mp (w.fixed o)) path
    rw [eq] at z
    exact (c.stalled t g).mp (add_left_cancel z)
  intro k
  by_contra no
  let r := left D d
  have d0 := b.proper o
  have d1 := Vertex.flip_proper (r := r) (a := a) d0
  obtain ⟨t,c⟩ := Dual.project D sphere g s.edge d1
  have z := (support_iff sphere o t b c (a := a)).mpr
    (fun _ _ e => (Vertex.flip_at d0 e).2)
  have q := (c.stalled t g).mpr (k _ (all_choices g o t nz z))
  change Vertex.flip _ p a r r = Vertex.flip _ p a r (left D d.symm) at q
  rw [Vertex.flip,Vertex.flip,ite_eq_left (.refl _),ite_eq_right no] at q
  exact nz (add_left_cancel (q.trans (eq.symm.trans (add_zero _).symm)))

include sphere in
theorem path_test (g : Geometry G) (s : Single G x y f) (b : Reads D x y p f)
    (nz : a ≠ 0) (xu : G.Adj x u) (xv : G.Adj x v) (yu : y ≠ u) (yv : y ≠ v) (uv : u ≠ v) :
    let d : G.Dart := ⟨(x,y),s.edge⟩
    Single G x y (turn G x y f a u) ↔
      (Vertex.chains (exterior D x y) p a).Reachable (left D d) (left D d.symm) :=
  (turn_test g s nz xu xv yu yv uv).trans (chain_iff sphere g s b nz).symm

end
end FourColor.Augment.Local.Port
