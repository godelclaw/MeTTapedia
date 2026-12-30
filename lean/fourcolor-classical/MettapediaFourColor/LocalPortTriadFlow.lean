import MettapediaFourColor.LocalPortTriadTriangles
import MettapediaFourColor.LocalPortMomentGain

/-!
# Integrating one edge field on the actual sphere
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment Binary.Restore
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {H : SimpleGraph (Face D)} (read : ReadsGraph D H)
  {x : Face D} {z : Fin 5 → Face D} {p q r : Face D → Ink}

def arc (D : Data G) (f : Face D → Face D → Ink) (i j : V) : Ink :=
  if a : G.Adj i j then f (left D ⟨(i,j),a⟩) (left D ⟨(j,i),a.symm⟩) else 0

def lift (D : Data G) (f : Face D → Face D → Ink) (s : ∀ i j, f i j = f j i) : Sym2 V → Ink :=
  Sym2.lift ⟨arc D f,by
    intro i j
    by_cases h : G.Adj i j
    · rw [arc,arc, dite_eq_left h, dite_eq_left h.symm]; exact s _ _
    simp [arc,h,show ¬ G.Adj j i from fun b => h b.symm]⟩

theorem along (f : Face D → Face D → Ink) (s : ∀ i j, f i j = f j i) (d : G.Dart) :
    lift D f s d.edge = f (left D d) (outer D d) := by
  change arc D f d.fst d.snd = _
  rw [arc,dite_eq_left d.adj]
  rfl


/-- The three faces in order at an actual primal vertex. -/
def Meeting (D : Data G) (i : V) (u v w : Face D) :=
  ∃ A B C : G.Dart, A.fst = i ∧ B.fst = i ∧ C.fst = i ∧
    A.snd ≠ B.snd ∧ A.snd ≠ C.snd ∧ B.snd ≠ C.snd ∧
    left D A = u ∧ outer D A = v ∧ left D B = v ∧ outer D B = w ∧
    left D C = w ∧ outer D C = u

variable {i : V} {u v w : Face D}

include sphere g in
theorem meeting (i : V) : ∃ u v w, Meeting D i u v w := by
  obtain ⟨j,h⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset i).card by
    rw [(G.card_neighborFinset_eq_degree i).trans
      ((degree_instance_independent i _ _).trans (g.cubic i))]; decide)
  have ij := (G.mem_neighborFinset _ _).mp h
  have rot := around_rho D sphere g
  have turn {j t : V} (ij : G.Adj i j) (it : G.Adj i t) (e : Local.around D i j = t) :
      outer D ⟨(i,j),ij⟩ = left D ⟨(i,t),it⟩ := by
    subst t
    unfold outer left
    rw [← around_dart D ij]
    exact (dartOrbitFace_phi_eq D.toRotationSystem ⟨(j,i),ij.symm⟩).symm
  let A : G.Dart := ⟨(i,j),ij⟩
  let B : G.Dart := ⟨(i,Local.around D i j),rot.near ij⟩
  let C : G.Dart := ⟨(i,back (Local.around D) i j),rot.near (rot.near ij)⟩
  obtain ⟨l,m,t⟩ := rot.three g ij
  exact ⟨left D A,left D B,left D C,A,B,C,rfl,rfl,rfl,(rot.away ij).symm,l.symm,m.symm,
    rfl,turn ij (rot.near ij) rfl,rfl,turn (rot.near ij) (rot.near (rot.near ij)) rfl,
    rfl,turn (rot.near (rot.near ij)) ij t⟩

include read in
theorem borders (a : Meeting D i u v w) : H.Adj u v ∧ H.Adj v w ∧ H.Adj w u := by
  obtain ⟨A,B,C,_,_,_,_,_,_,l,m,n,o,s,t⟩ := a
  exact ⟨(read _ _).mpr ⟨A,l,m⟩,(read _ _).mpr ⟨B,n,o⟩,(read _ _).mpr ⟨C,s,t⟩⟩

include g in
theorem carry (a : Meeting D i u v w) {f : Face D → Face D → Ink}
    (s : ∀ i j, f i j = f j i) :
    amount G (lift D f s) i = f u v + (f v w + f w u) := by
  obtain ⟨⟨⟨i₀,j⟩,ij⟩,⟨⟨i₁,k⟩,ik⟩,⟨⟨i₂,l⟩,il⟩,a,b,c,h,m,n,h₀,h₁,h₂,h₃,h₄,h₅⟩ := a
  change i₀ = i at a
  change i₁ = i at b
  change i₂ = i at c
  subst i₀ i₁ i₂
  rw [amount_at g ij ik il h m n]
  let A : G.Dart := ⟨(i,j),ij⟩
  let B : G.Dart := ⟨(i,k),ik⟩
  let C : G.Dart := ⟨(i,l),il⟩
  change lift D f s A.edge + (lift D f s B.edge + lift D f s C.edge) = _
  rw [along f s A,along f s B,along f s C]
  exact congrArg₂ (· + ·) (congrArg₂ f h₀ h₁)
    (congrArg₂ (· + ·) (congrArg₂ f h₂ h₃) (congrArg₂ f h₄ h₅))

include sphere g read

theorem closed {f : Face D → Face D → Ink} (s : ∀ i j, f i j = f j i)
    (b : Integrable H f) : Boundary G (lift D f s) 0 := by
  intro i j k l ij ik il jk jl kl
  obtain ⟨u,v,w,a⟩ := meeting sphere g i
  obtain ⟨h,m,n⟩ := borders read a
  rw [← amount_at g ij ik il jk jl kl,carry g a s]
  exact b h m n

theorem assemble (ring : Ring H x z) (cyc : Blink.Cyclic H z)
    (t : Triple H x z p q r) (law : Law (holeAt H x) p q r) :
    ∃ c, Vertex.Proper H c ∧ ∀ ⦃i j⦄, H.Adj i j → c i + c j = edge x p q r i j := by
  have a := (exact_test ring cyc t).mpr law
  have b := closed sphere g read (symmetric x p q r) a
  obtain ⟨c,m⟩ := FaceCut.integrate D sphere g b
  have ret : ∀ ⦃i j⦄, H.Adj i j → c i + c j = edge x p q r i j := by
    intro i j ij
    obtain ⟨d,rfl,rfl⟩ := (read _ _).mp ij
    exact (m d).trans (along _ _ d)
  exact ⟨c,fun i j h e => clear x p q r i j ((ret h).symm.trans ((ink_zero _ _).mpr e)),ret⟩


end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
