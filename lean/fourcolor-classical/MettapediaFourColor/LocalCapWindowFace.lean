import MettapediaFourColor.LocalCapWindow

/-!
# Four transitions on one remote face

Use the two membership bits to label each vertex. Away from the common
edge, neighbouring labels agree or follow one side of the square of
bit pairs. If a face misses any side, one bit or one corner indicator
detects exactly the crossings of the bottom side.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality FaceCut
open GoertzelV24OrbitFaceCyclicOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G F H : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) {d : G.Dart} {S T : V → Prop} {f : OrbitFace D.toRotationSystem}

theorem third {x y : V} (p : Partner G F H x y) (s : Side G F x y S)
    (t : Side G H x y T) (len : ShortFaces.size D.toRotationSystem (face D d) = 5)
    (ends : (d.fst = x ∧ d.snd = y) ∨ (d.fst = y ∧ d.snd = x))
    (bad : ¬bitOn D (band G S T) (face D d)) :
    S ((D.toRotationSystem.phi ^ 3) d).fst ∧ ¬T ((D.toRotationSystem.phi ^ 3) d).fst := by
  obtain ⟨z,u,_,diff,l,r⟩ := sees D bad
  have pick : ∃ a ∈ orbitFaceDarts D.toRotationSystem (face D d), S a.fst ∧ ¬ T a.fst := by
    by_cases h : S z.fst
    · exact ⟨z,u,h,l⟩
    refine ⟨_,(mem_orbitFaceDarts_iff D.toRotationSystem _ _).mpr
      ((dartOrbitFace_phi_eq D.toRotationSystem z).trans
        ((mem_orbitFaceDarts_iff D.toRotationSystem _ _).mp u)),?_⟩
    have eq : (D.toRotationSystem.phi z).fst = z.snd := D.vertexRotation_fst _
    rw [eq]
    exact ⟨Classical.byContradiction fun n => diff (iff_of_false h n),r⟩
  obtain ⟨a,m,ha,na⟩ := pick
  have far (v) (h : v = d.fst ∨ v = d.snd) (e : G.Adj v a.fst) : False := by
    apply na
    apply (s.agree t p _).mp ha
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h with rfl|rfl <;> tauto
  obtain ⟨k,b,c,w⟩ := far_index D d a m rfl far
  have eq : k = 3 := by omega
  rw [← eq,w]
  exact ⟨ha,na⟩

def SquareOn (S T : V → Prop) (f : OrbitFace D.toRotationSystem) :=
  Meets D (band G S T) f ∧ Meets D (band G S (fun i => ¬ T i)) f ∧
  Meets D (band G T S) f ∧ Meets D (band G T (fun i => ¬ S i)) f

theorem SquareOn.swap (h : SquareOn D S T f) : SquareOn D T S f :=
  ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

private theorem missing_sides {a b c d : Prop} (w : (a ↔ b) ∨ (c ↔ d)) :
    (¬(¬(a ↔ b) ∧ ¬¬c ∧ ¬¬d) → ((¬(a ↔ b) ∧ ¬c ∧ ¬d) ↔ ¬(a ↔ b))) ∧
    (¬(¬(c ↔ d) ∧ ¬a ∧ ¬b) → ((¬(a ↔ b) ∧ ¬c ∧ ¬d) ↔ ¬((¬a ∧ ¬c) ↔ (¬b ∧ ¬d)))) ∧
    (¬(¬(c ↔ d) ∧ ¬¬a ∧ ¬¬b) → ((¬(a ↔ b) ∧ ¬c ∧ ¬d) ↔ ¬((a ∧ ¬c) ↔ (b ∧ ¬d)))) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all

theorem square_on {x y : V} (p : Partner G F H x y)
    (ends : (d.fst = x ∧ d.snd = y) ∨ (d.fst = y ∧ d.snd = x))
    (s : Side G F x y S) (t : Side G H x y T)
    (l : f ≠ face D d) (r : f ≠ face D d.symm) (bad : ¬bitOn D (band G S T) f) :
    SquareOn D S T f := by
  have move (u : G.Dart) (inc : u ∈ orbitFaceDarts D.toRotationSystem f) :
      (S u.fst ↔ S u.snd) ∨ (T u.fst ↔ T u.snd) := by
    by_contra hh
    have h := not_or.mp hh
    have eq : u.edge = d.edge :=
      ((p.shared _ _).mp ⟨s.costs _ _ u.adj h.1,t.costs _ _ u.adj h.2⟩).trans
        (by
          rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · rfl
          exact Sym2.eq_swap)
    have w := ((mem_orbitFaceDarts_iff D.toRotationSystem _ _).mp inc).symm
    rcases (dart_edge_eq_iff _ _).mp eq with a|a
    · exact l (w.trans (congrArg (face D) a))
    exact r (w.trans (congrArg (face D) a))
  refine ⟨sees D bad,?_,?_,?_⟩
  · by_contra h
    apply bad
    refine ⟨S, fun u inc => ?_⟩
    have w := move u inc
    have n : ¬(¬(S u.fst ↔ S u.snd) ∧ ¬¬T u.fst ∧ ¬¬T u.snd) :=
      fun z => h ⟨u,inc,u.adj,z⟩
    change (G.Adj u.fst u.snd ∧ ¬(S u.fst ↔ S u.snd) ∧ ¬T u.fst ∧ ¬T u.snd) ↔ _
    exact (and_iff_right u.adj).trans ((missing_sides w).1 n)
  · by_contra h
    apply bad
    refine ⟨fun i => ¬S i ∧ ¬T i, fun u inc => ?_⟩
    have w := move u inc
    have n : ¬(¬(T u.fst ↔ T u.snd) ∧ ¬S u.fst ∧ ¬S u.snd) :=
      fun z => h ⟨u,inc,u.adj,z⟩
    change (G.Adj u.fst u.snd ∧ ¬(S u.fst ↔ S u.snd) ∧ ¬T u.fst ∧ ¬T u.snd) ↔ _
    exact (and_iff_right u.adj).trans ((missing_sides w).2.1 n)
  · by_contra h
    apply bad
    refine ⟨fun i => S i ∧ ¬T i, fun u inc => ?_⟩
    have w := move u inc
    have n : ¬(¬(T u.fst ↔ T u.snd) ∧ ¬¬S u.fst ∧ ¬¬S u.snd) :=
      fun z => h ⟨u,inc,u.adj,z⟩
    change (G.Adj u.fst u.snd ∧ ¬(S u.fst ↔ S u.snd) ∧ ¬T u.fst ∧ ¬T u.snd) ↔ _
    exact (and_iff_right u.adj).trans ((missing_sides w).2.2 n)

end
end FourColor.Augment.Local.Cap
