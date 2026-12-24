import MettapediaFourColor.LocalPortPhasePorts
import MettapediaFourColor.LocalCapWall

/-!
# Counting the boundary of a region from its corners

Give the faces of the cubic sphere values constant across matching
edges. Sum the values at each vertex using only its two
outgoing darts off the matching. This gives the change
of face value across either of those edges. Adding over all vertices
counts exactly the odd faces, since the matched darts cancel in pairs.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}

def Flat (D : Data K) (M : SimpleGraph V) (p : Face D → Ink) :=
  ∀ d : K.Dart, M.Adj d.fst d.snd → p (left D d) = p (left D d.symm)

def term (D : Data K) (M : SimpleGraph V) (p : Face D → Ink) (d : K.Dart) :=
  if M.Adj d.fst d.snd then 0 else p (left D d)

def loadAt (D : Data K) (M : SimpleGraph V) (p : Face D → Ink) (i : V) :=
  ∑ d ∈ Finset.univ.filter (fun d : K.Dart => d.fst = i), term D M p d

def oddFaces (D : Data K) :=
  Finset.univ.filter (fun f : Face D => Odd (ShortFaces.size D.toRotationSystem f))

theorem total (s : Flat D M p) :
    ∑ i, loadAt D M p i = ∑ f ∈ oddFaces D, p f := by
  have zero : (∑ d : K.Dart, if M.Adj d.fst d.snd then p (left D d) else 0) = 0 := by
    apply Finset.sum_involution (fun d _ => d.symm)
    · intro d _
      by_cases e : M.Adj d.fst d.snd
      · rw [ite_eq_left e,ite_eq_left (show M.Adj d.symm.fst d.symm.snd from e.symm),
          s d e,ink_twice]
      have r : ¬ M.Adj d.symm.fst d.symm.snd := fun h => e h.symm
      rw [ite_eq_right e,ite_eq_right r,add_zero]
    · intro u _ _ h
      exact u.adj.ne (congrArg (fun z : K.Dart => z.snd) h)
    · intro u _; exact u.symm_symm
    · intro u _; exact Finset.mem_univ _
  unfold loadAt
  rw [Finset.sum_fiberwise Finset.univ (fun d : K.Dart => d.fst) (term D M p)]
  calc
    _ = ∑ d : K.Dart, p (left D d) := by
      nth_rw 1 [← add_zero (∑ d, term D M p d),← zero]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by unfold term; split <;> simp
    _ = _ := by
      rw [← Finset.sum_fiberwise Finset.univ (left D) (fun d => p (left D d))]
      rw [oddFaces,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      have eq : Finset.univ.filter (fun d : K.Dart => left D d = f) =
          orbitFaceDarts D.toRotationSystem f := by
        ext d
        rw [Finset.mem_filter,mem_orbitFaceDarts_iff]
        simp [left]
      rw [eq]
      have same : (∑ d ∈ orbitFaceDarts D.toRotationSystem f, p (left D d)) =
          ∑ _ ∈ orbitFaceDarts D.toRotationSystem f, p f :=
        Finset.sum_congr rfl fun d h => congrArg p ((mem_orbitFaceDarts_iff _ _ _).mp h)
      refine same.trans ?_
      rw [Finset.sum_const]
      change _ = if Odd (orbitFaceDarts D.toRotationSystem f).card then p f else 0
      generalize (orbitFaceDarts D.toRotationSystem f).card = n
      rcases Nat.even_or_odd n with e|e
      · obtain ⟨k,rfl⟩ := e
        simp
      obtain ⟨k,rfl⟩ := e
      simp [two_mul]

include g in
theorem triple (ij : K.Adj i j) (ik : K.Adj i k) (il : K.Adj i l)
    (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    loadAt D M p i = term D M p ⟨(i,j),ij⟩ +
      (term D M p ⟨(i,k),ik⟩ + term D M p ⟨(i,l),il⟩) := by
  let a : K.Dart := ⟨(i,j),ij⟩
  let b : K.Dart := ⟨(i,k),ik⟩
  let c : K.Dart := ⟨(i,l),il⟩
  have eq : Finset.univ.filter (fun d : K.Dart => d.fst = i) = {a,b,c} := by
    ext d
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro h
      have e : K.Adj i d.snd := h ▸ d.adj
      rcases list_three g ij ik il jk jl kl _ e with t|t|t
      · exact .inl (Dart.ext _ _ (Prod.ext h t))
      · exact .inr (.inl (Dart.ext _ _ (Prod.ext h t)))
      exact .inr (.inr (Dart.ext _ _ (Prod.ext h t)))
    rintro (rfl|rfl|rfl) <;> rfl
  have ab : a ≠ b := fun h => jk (congrArg (fun z : K.Dart => z.snd) h)
  have ac : a ≠ c := fun h => jl (congrArg (fun z : K.Dart => z.snd) h)
  have bc : b ≠ c := fun h => kl (congrArg (fun z : K.Dart => z.snd) h)
  rw [loadAt,eq,Finset.sum_insert (by simp [ab,ac]),Finset.sum_pair bc]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
