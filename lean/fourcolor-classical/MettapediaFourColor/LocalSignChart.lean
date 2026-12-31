import MettapediaFourColor.LocalSignTransport

/-!
# Testing the sign equations in arbitrary local coordinates
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (g : Geometry G)


/-- The order at each vertex can be given without a planar embedding.
In a cubic graph its first two entries determine the third. -/
structure Chart (G : SimpleGraph V) where
  a : V → V
  b : V → V
  left : ∀ i, G.Adj i (a i)
  right : ∀ i, G.Adj i (b i)
  ne : ∀ i, a i ≠ b i

def Chart.first (A : Chart G) (v : V) : G.Dart := ⟨(v,A.a v),A.left v⟩
def Chart.second (A : Chart G) (v : V) : G.Dart := ⟨(v,A.b v),A.right v⟩

def Chart.score (A : Chart G) (f : Sym2 V → Ink) : Quarter :=
  ∑ d : G.Dart, turn (f s(d.fst,A.a d.fst)) (f s(d.fst,A.b d.fst))

def Chart.reversals (A : Chart G) (D : Data G) (v : V) : Bool :=
  decide (D.vertexRotation (A.first v) ≠ A.second v)

theorem triangle : ∀ a b c, a + (b + c) = 0 → turn a b = turn b c :=
  by decide +kernel

private def slope (d : G.Dart) (f : Sym2 V → Ink) :=
  turn (f d.edge) (f (D.vertexRotation d).edge)

variable {f : Sym2 V → Ink}

include sph g in
private theorem propagate (h : Boundary G f 0) (d : G.Dart) :
    slope D d f = slope D (D.vertexRotation d) f := by
  let r := D.vertexRotation
  have third : r (r (r d)) = d :=
    rho_cube_apply_of_isCubic D.toRotationSystem sph.spherical.cubic sph.vertexRotationCyclic d
  have a : ∀ d, d.snd ≠ (r d).snd := genuine D sph g
  have b : d.snd ≠ (r (r d)).snd := by
    simpa only [third] using (a (r (r d))).symm
  have fix : ∀ u, (r u).fst = u.fst := D.vertexRotation_fst
  have h1 := (r d).adj
  have h2 := (r (r d)).adj
  rw [fix] at h1
  rw [fix,fix] at h2
  apply triangle
  change f s(d.fst,d.snd) + (f s((r d).fst,(r d).snd) +
    f s((r (r d)).fst,(r (r d)).snd)) = 0
  rw [fix,fix,fix]
  exact h _ _ _ _ d.adj h1 h2 (a _) b (a _)

include sph g in
private theorem equal_at (h : Boundary G f 0) (d e : G.Dart) (a : d.fst = e.fst) :
    slope D d f = slope D e f := by
  have same : D.vertexRotation.SameCycle d e := sph.vertexRotationCyclic d e a
  obtain ⟨n,hn⟩ := same.exists_nat_pow_eq
  subst e
  clear same a
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (propagate D sph g h _)

include sph g in
private theorem directions (A : Chart G) (v : V) (ne : D.vertexRotation (A.first v) ≠ A.second v) :
    D.vertexRotation (A.second v) = A.first v := by
  let r := D.vertexRotation
  let d := A.first v
  let e := A.second v
  have fst : ∀ u, (r u).fst = u.fst := D.vertexRotation_fst
  have adj := (r d).adj
  rw [fst] at adj
  have neq : (r d).snd ≠ e.snd := fun h =>
    ne (Dart.ext _ _ (Prod.ext (fst d) h))
  have a := (r e).adj
  rw [fst] at a
  obtain ⟨z,zb,zc,all⟩ := last_neighbor g adj (A.right v) neq
  have za : d.snd = z := by
    rcases (all d.snd).mp d.adj with eq|eq|eq
    · exact ((genuine D sph g d) eq).elim
    · exact eq
    exact (A.ne v eq).elim
  have sb : (r e).snd = z := by
    rcases (all (r e).snd).mp a with eq|eq|eq
    · have h : r e = r d := Dart.ext _ _ (Prod.ext ((fst e).trans (fst d).symm) eq)
      exact (A.ne v (congrArg (fun u : G.Dart => u.snd) (r.injective h).symm)).elim
    · exact eq
    exact (genuine D sph g e eq.symm).elim
  exact Dart.ext _ _ (Prod.ext (fst e) (sb.trans za.symm))

include sph g in
theorem in_chart (A : Chart G) (h : Boundary G f 0) :
    A.score f = read D (A.reversals D) f := by
  refine sum_congr rfl fun d _ => ?_
  simp only [Chart.reversals,decide_eq_true_eq]
  split
  · rename_i ne
    have e := equal_at D sph g h d (A.second d.fst) rfl
    unfold slope at e
    rw [directions D sph g A _ ne] at e
    apply add_left_cancel (a := turn (f d.edge) (f (D.vertexRotation d).edge))
    rw [flip,e]
    exact flip _ _
  · rename_i ne
    have e := equal_at D sph g h d (A.first d.fst) rfl
    unfold slope at e
    rw [not_not.mp ne] at e
    exact e.symm

end
end FourColor.Augment.Local.Sign
