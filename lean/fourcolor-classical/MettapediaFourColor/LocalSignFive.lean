import MettapediaFourColor.LocalSignComplete
import MettapediaFourColor.LocalGeometric

/-!
# Two disjoint contacts suffice on any pentagon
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

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

variable {R : V → V → V} {l m : V} {x y : V → Trit}

theorem trit_step : ∀ a b c : Trit, a + b + c = 0 →
    c-b = b-a ∧ a-c = b-a := by decide +kernel

omit [DecidableEq V] in
include g in
theorem aligned (r : Rho G R) (order : ∀ i, R i (A.a i) = A.b i)
    (s : Balanced G f) (ij : G.Adj i j) :
    A.row f i = f s(i,R i j) - f s(i,j) := by
  obtain ⟨l,la,lb,m⟩ := last_neighbor g (A.left i) (A.right i) (A.ne i)
  have il := (m l).mpr (.inr (.inl rfl))
  have b := trit_step _ _ _ (s _ _ _ _ (A.left i) (A.right i) il (A.ne i) la.symm lb.symm)
  obtain ⟨u,v⟩ := r.cycle (A.left i) (A.right i) il (A.ne i) la.symm lb.symm (order i)
  rcases (m _).mp ij with h|h|h
  · rw [h,order]; rfl
  · rw [h,v]; exact b.2.symm
  rw [h,u]
  exact b.1.symm

omit [DecidableEq V] in
include g in
theorem face_sum (r : Rho G R) (order : ∀ i, R i (A.a i) = A.b i)
    (rim : Rim G R i j k l m) (t : A.image x) :
    x i + x j + x k + x l + x m = 0 := by
  obtain ⟨f,s,rfl⟩ := t
  rw [aligned g r order s rim.mi.symm,aligned g r order s rim.ij.symm,
    aligned g r order s rim.jk.symm,aligned g r order s rim.kl.symm,
    aligned g r order s rim.lm.symm,rim.ri,rim.rj,rim.rk,rim.rl,rim.rm]
  rw [Sym2.eq_swap (a := j) (b := i),Sym2.eq_swap (a := k) (b := j),
    Sym2.eq_swap (a := l) (b := k),Sym2.eq_swap (a := m) (b := l),
    Sym2.eq_swap (a := i) (b := m)]
  abel

theorem two_pairs : ∀ a b c d t : Trit, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → t ≠ 0 →
    a + b + c + d + t = 0 → a = b ∨ c = d := by decide +kernel

omit [DecidableEq V] in
include g in
/-- Fixed, independent choices of the two openings. The resulting
test requires success at just one. -/
theorem two_contacts (c : Coherent A) (r : Rho G R)
    (order : ∀ i, R i (A.a i) = A.b i)
    (rim : Rim G R i j k l m) (a : A.image x) (ij : only x i j)
    (b : A.image y) (kl : only y k l) :
    TaitColorable G ↔ OddUpdate A x ∨ OddUpdate A y := by
  rw [odd_update_iff g c a rim.ij ij,odd_update_iff g c b rim.kl kl]
  constructor
  · intro proper
    obtain ⟨z,t,h⟩ := complete g A proper
    have q := face_sum g r order rim t
    rcases two_pairs _ _ _ _ _ (h _) (h _) (h _) (h _) (h _) q with u|v
    · exact .inl ⟨z,t,h,u⟩
    exact .inr ⟨z,t,h,v⟩
  rintro (⟨z,t,h,_⟩|⟨z,t,h,_⟩) <;> exact recover g t h

end
end FourColor.Augment.Local.Sign
