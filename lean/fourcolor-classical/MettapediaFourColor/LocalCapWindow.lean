import MettapediaFourColor.LocalCapRemote

/-!
# Intersections for connected choices of the two sides

A side contains x, omits y, and is constant on components outside
the chosen matching. It need only be connected on the x side. In
particular we can always take the cycle containing x when the two
ends of the mark are separated. No hypothesis about the other faces
or about the available marks forming a cut is needed.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality FaceCut
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V} {x y i j : V} {S T : V → Prop}

structure Side (G F : SimpleGraph V) (x y : V) (S : V → Prop) : Prop where
  start : S x
  stop : ¬S y
  costs : ∀ i j, G.Adj i j → ¬(S i ↔ S j) → F.Adj i j
  path : ∀ i, S i → (inside G S).Reachable x i

theorem Side.cycle (n : ¬(G \ F).Reachable x y) :
    Side G F x y ((G \ F).Reachable x) := by
  refine ⟨.refl _,n,?_,?_⟩
  · intro i j e h
    by_contra f
    have r := (show (G \ F).Adj i j from ⟨e,f⟩).reachable
    exact h ⟨fun a => a.trans r,fun b => b.trans r.symm⟩
  intro i w
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact .refl _
  | @tail a b t e ih =>
    have u := (reachable_iff_reflTransGen _ _).mpr t
    exact ih.trans (Adj.reachable (G := inside G ((G \ F).Reachable x))
      ⟨e.1,u,u.trans e.reachable⟩)

theorem Side.holds (s : Side G F x y S) (e : (G \ F).Adj i j) : S i ↔ S j :=
  Classical.byContradiction fun n => e.2 (s.costs i j e.1 n)

theorem Side.agree (s : Side G F x y S) (t : Side G H x y T)
    (p : Partner G F H x y) (near : G.Adj x i ∨ G.Adj y i) : S i ↔ T i := by
  rcases near with e|e
  · by_cases eq : i = y
    · subst i; exact iff_of_false s.stop t.stop
    exact (s.holds (p.off_arm e eq)).symm.trans
      ((iff_of_true s.start t.start).trans (t.holds (p.symm.off_arm e eq)))
  by_cases eq : i = x
  · subst i; exact iff_of_true s.start t.start
  exact (s.holds (p.rev.off_arm e eq)).symm.trans
    ((iff_of_false s.stop t.stop).trans (t.holds (p.rev.symm.off_arm e eq)))

def band (G : SimpleGraph V) (S T : V → Prop) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ¬(S i ↔ S j) ∧ ¬ T i ∧ ¬ T j
  symm := ⟨fun _ _ h => ⟨h.1.symm,fun e => h.2.1 e.symm,h.2.2.2,h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
/-- Follow the y-cycle of the second matching to its first entry into
S. This edge has a detour via the initial mark and the inside of S. -/
theorem first_entry_of_touch (g : Geometry G) (p : Partner G F H x y)
    (hit : ∃ i, (G \ F).Reachable x i ∧ (G \ H).Reachable y i)
    (s : Side G F x y S) (t : Side G H x y T)
    (omitFace : OrbitFace D.toRotationSystem) :
    ∃ f, f ≠ omitFace ∧ ¬bitOn D (band G S T) f := by
  obtain ⟨z,u,v⟩ := hit
  by_contra! h
  let A := G \ band G S T
  have within : inside G S ≤ A := fun _ _ e =>
    ⟨e.1,fun k => k.2.1 (iff_of_true e.2.1 e.2.2)⟩
  have start : A.Adj x y := ⟨p.edge,fun k => k.2.2.1 t.start⟩
  have go (i) (r : (G \ H).Reachable y i) : ¬S i ∧ ¬T i ∧ A.Reachable y i := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact ⟨s.stop,t.stop,.refl _⟩
    | @tail a b _ e ih =>
      have tb : ¬ T b := fun l => ih.2.1 ((t.holds e).mpr l)
      have sb : ¬ S b := by
        intro l
        exact separates_except D sphere g omitFace h e.1
          ⟨e.1,fun w => ih.1 (w.mpr l),ih.2.1,tb⟩
          ((ih.2.2.symm.trans start.symm.reachable).trans ((s.path b l).mono within))
      have ab : A.Adj a b := ⟨e.1,fun k => k.2.1 (iff_of_false ih.1 sb)⟩
      exact ⟨sb,tb,ih.2.2.trans ab.reachable⟩
  apply (go z v).1
  clear v
  rw [reachable_iff_reflTransGen] at u
  induction u with
  | refl => exact s.start
  | tail _ e ih => exact (s.holds e).mp ih

include sphere in
theorem first_entry (g : Geometry G) (p : Partner G F H x y)
    (five : Five G x y) (no : ¬Success G F)
    (s : Side G F x y S) (t : Side G H x y T)
    (omitFace : OrbitFace D.toRotationSystem) :
    ∃ f, f ≠ omitFace ∧ ¬bitOn D (band G S T) f :=
  first_entry_of_touch D sphere g p (five.touch g p no) s t omitFace

end
end FourColor.Augment.Local.Cap
