import MettapediaFourColor.LocalWheelHatPaths
import MettapediaFourColor.JointWheelExterior

/-!
# Actual connected open boundaries supplied by wheel geometry

The external interval of each retained hat star joins consecutive free
attachments. Every vertex adjacent to the contracted cluster lies on one
of those intervals or is a free attachment. These paths stay inside the
open boundary itself, so they survive simultaneous separated reductions.
The result uses the explicit geometric domain and no noncolourability.
-/

namespace FourColor.LocalWheelOpenBoundary

open SimpleGraph
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open LocalWheelHatPaths (petal hat free star hatBase outside)

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Finite V]
  {G : SimpleGraph V} [G.LocallyFinite]
  (R₀ : SimpleGraphDartRotation.Data G)
  {n : ℕ} (d : G.Dart) (geometry : LocalWheelDomain.Data R₀ d.fst) (degree : G.degree d.fst = n + 5)
  (pairs : Finset (Index n))
  (profile : ∀ i : Index n, G.degree (petal R₀ d i) =
    if i ∈ pairs ∨ i - 1 ∈ pairs then 5 else 6)

abbrev q := LocalMatchedWheel.quotient R₀ d geometry degree pairs profile

def boundary : Set V := {x | q R₀ d geometry degree pairs profile x ≠ none ∧
  ∃ y, q R₀ d geometry degree pairs profile y = none ∧ G.Adj y x}

theorem free_boundary (i : Index n) :
    free R₀ d geometry degree pairs profile i ∈ boundary R₀ d geometry degree pairs profile :=
  ⟨LocalWheelHatPaths.free_survives R₀ d geometry degree pairs profile i,
    petal R₀ d i, LocalMatchedWheel.quotient_petal R₀ d geometry degree pairs profile i,
    LocalMatchedWheel.free_attached R₀ d geometry degree pairs profile i⟩

def freeVertex (i : Index n) : boundary R₀ d geometry degree pairs profile :=
  ⟨free R₀ d geometry degree pairs profile i, free_boundary R₀ d geometry degree pairs profile i⟩

theorem star_boundary (i : Index n) (kept : i ∉ pairs) (p : ℕ)
    (lower : 1 ≤ p) (upper : p + 1 < G.degree (hat R₀ d geometry degree pairs profile i)) :
    star R₀ d geometry degree pairs profile i p ∈ boundary R₀ d geometry degree pairs profile := by
  have edge := (WheelNeighborhood.around R₀
    (hatBase R₀ d geometry degree pairs profile i) p).adj
  rw [WheelNeighborhood.around_fst] at edge
  exact ⟨LocalWheelHatPaths.interior_survives R₀ d geometry degree pairs profile
      i kept p lower upper, hat R₀ d geometry degree pairs profile i,
    LocalWheelHatPaths.retained_erased R₀ d geometry degree pairs profile _ ⟨i, kept, rfl⟩,
    edge⟩

theorem consecutive_free (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (i : Index n) :
    (G.induce (boundary R₀ d geometry degree pairs profile)).Reachable
      (freeVertex R₀ d geometry degree pairs profile i)
      (freeVertex R₀ d geometry degree pairs profile (i + 1)) := by
  by_cases marked : i ∈ pairs
  · have paired := LocalMatchedWheel.paired_free R₀ d geometry degree pairs profile
      disjoint i marked
    have same : freeVertex R₀ d geometry degree pairs profile i =
        freeVertex R₀ d geometry degree pairs profile (i + 1) :=
      Subtype.ext (congrArg (fun x : LocalMatchedWheel.Exterior R₀ d (n := n) =>
        x.val) paired)
    rw [same]
  · have room := geometry.minimum_degree (hat R₀ d geometry degree pairs profile i)
    have path := RotationStarArc.reachable R₀ geometry.triangular
      (hatBase R₀ d geometry degree pairs profile i)
      (boundary R₀ d geometry degree pairs profile) 1
      (G.degree (hat R₀ d geometry degree pairs profile i) - 2) (by omega)
      (fun p hp upper => star_boundary R₀ d geometry degree pairs profile i marked p hp (by omega))
    change (G.induce (boundary R₀ d geometry degree pairs profile)).Reachable
      ⟨star R₀ d geometry degree pairs profile i 1, _⟩
      ⟨star R₀ d geometry degree pairs profile i
        (G.degree (hat R₀ d geometry degree pairs profile i) - 2), _⟩ at path
    simpa only [LocalWheelHatPaths.star_first R₀ d geometry degree pairs profile i marked,
      LocalWheelHatPaths.star_before_last R₀ d geometry degree pairs profile i marked,
      freeVertex] using path

theorem free_to_free (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) (i j : Index n) :
    (G.induce (boundary R₀ d geometry degree pairs profile)).Reachable
      (freeVertex R₀ d geometry degree pairs profile i)
      (freeVertex R₀ d geometry degree pairs profile j) := by
  have go : ∀ k (bound : k < n + 5),
      (G.induce (boundary R₀ d geometry degree pairs profile)).Reachable
        (freeVertex R₀ d geometry degree pairs profile 0)
        (freeVertex R₀ d geometry degree pairs profile ⟨k, bound⟩) := by
    intro k
    induction k with
    | zero => intro bound; exact .refl _
    | succ k ih =>
      intro bound
      have prior := ih (show k < n + 5 by omega)
      have step := consecutive_free R₀ d geometry degree pairs profile disjoint
        (⟨k, by omega⟩ : Index n)
      have next : (⟨k, by omega⟩ : Index n) + 1 = ⟨k + 1, bound⟩ := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt bound]
      rw [next] at step
      exact prior.trans step
  exact (go i.val i.isLt).symm.trans (go j.val j.isLt)

theorem hat_neighbor_to_free (i : Index n) (kept : i ∉ pairs)
    (v : boundary R₀ d geometry degree pairs profile)
    (edge : G.Adj (hat R₀ d geometry degree pairs profile i) v.val) :
    (G.induce (boundary R₀ d geometry degree pairs profile)).Reachable
      v (freeVertex R₀ d geometry degree pairs profile i) := by
  obtain ⟨p, bound, eq⟩ := FacialStarCompletion.covers R₀ geometry.cyclic
    (hatBase R₀ d geometry degree pairs profile i)
    (⟨(hat R₀ d geometry degree pairs profile i, v.val), edge⟩ : G.Dart) rfl
  change p < G.degree (hat R₀ d geometry degree pairs profile i) at bound
  have value : star R₀ d geometry degree pairs profile i p = v.val :=
    congrArg (fun e : G.Dart => e.snd) eq
  have lower : 1 ≤ p := by
    by_contra low
    have zero : p = 0 := by omega
    exact LocalWheelHatPaths.outside_ne_petal R₀ d geometry degree pairs profile
      v.val v.property.1 i (value.symm.trans (by rw [zero]; rfl))
  have upper : p + 1 < G.degree (hat R₀ d geometry degree pairs profile i) := by
    by_contra high
    have last : p = G.degree (hat R₀ d geometry degree pairs profile i) - 1 := by omega
    have same : v.val = petal R₀ d (i + 1) := value.symm.trans (by
      rw [last]; exact LocalWheelHatPaths.star_last R₀ d geometry degree pairs profile i kept)
    exact LocalWheelHatPaths.outside_ne_petal R₀ d geometry degree pairs profile
      v.val v.property.1 (i + 1) same
  have path := RotationStarArc.reachable R₀ geometry.triangular
    (hatBase R₀ d geometry degree pairs profile i)
    (boundary R₀ d geometry degree pairs profile) 1 p lower
    (fun k hk hkp => star_boundary R₀ d geometry degree pairs profile i kept k hk (by omega))
  change (G.induce (boundary R₀ d geometry degree pairs profile)).Reachable
    ⟨star R₀ d geometry degree pairs profile i 1, _⟩
    ⟨star R₀ d geometry degree pairs profile i p, _⟩ at path
  simpa only [LocalWheelHatPaths.star_first R₀ d geometry degree pairs profile i kept,
    value, freeVertex] using path.symm

theorem erased_cases (v : V) (erased : q R₀ d geometry degree pairs profile v = none) :
    v = d.fst ∨ (∃ i : Index n, v = petal R₀ d i) ∨
      v ∈ LocalWheelIndependentHats.retained R₀ d geometry degree pairs profile := by
  by_cases hub : v = d.fst
  · exact Or.inl hub
  by_cases rim : ∃ i : Index n, v = petal R₀ d i
  · exact Or.inr (Or.inl rim)
  right; right
  by_contra not_hat
  exact LocalWheelHatPaths.outside_of_noncore R₀ d geometry degree pairs profile v
    hub (by simpa only [not_exists] using rim) not_hat erased

theorem neighbor_to_root (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs)
    (u : V) (erased : q R₀ d geometry degree pairs profile u = none)
    (v : boundary R₀ d geometry degree pairs profile) (edge : G.Adj u v.val) :
    (G.induce (boundary R₀ d geometry degree pairs profile)).Reachable
      v (freeVertex R₀ d geometry degree pairs profile 0) := by
  rcases erased_cases R₀ d geometry degree pairs profile u erased with rfl | ⟨i, rfl⟩ | kept
  · obtain ⟨i, same⟩ := WheelNeighborhood.covers R₀ d geometry.cyclic degree edge
    exact (LocalWheelHatPaths.outside_ne_petal R₀ d geometry degree pairs profile
      v.val v.property.1 i same.symm).elim
  · let exterior : LocalMatchedWheel.Exterior R₀ d (n := n) :=
      ⟨v.val, LocalWheelHatPaths.outside_ne_hub R₀ d geometry degree pairs profile
        v.val v.property.1,
        fun j => LocalWheelHatPaths.outside_ne_petal R₀ d geometry degree pairs profile
          v.val v.property.1 j⟩
    rcases LocalMatchedWheel.attachments R₀ d geometry degree pairs profile disjoint
        i exterior edge with hat | same
    · exact (v.property.1 (LocalWheelHatPaths.retained_erased
        R₀ d geometry degree pairs profile v.val hat)).elim
    · have vertex : v = freeVertex R₀ d geometry degree pairs profile i :=
        Subtype.ext (congrArg (fun x : LocalMatchedWheel.Exterior R₀ d (n := n) =>
          x.val) same)
      rw [vertex]
      exact free_to_free R₀ d geometry degree pairs profile disjoint i 0
  · obtain ⟨i, hi, same⟩ := kept
    change hat R₀ d geometry degree pairs profile i = u at same
    have actual : G.Adj (hat R₀ d geometry degree pairs profile i) v.val := by
      rw [same]; exact edge
    exact (hat_neighbor_to_free R₀ d geometry degree pairs profile i hi v actual).trans
      (free_to_free R₀ d geometry degree pairs profile disjoint i 0)

theorem connected (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    (G.induce (boundary R₀ d geometry degree pairs profile)).Connected := by
  let root := freeVertex R₀ d geometry degree pairs profile 0
  let : Nonempty (boundary R₀ d geometry degree pairs profile) := ⟨root⟩
  have reaches (v : boundary R₀ d geometry degree pairs profile) :
      (G.induce (boundary R₀ d geometry degree pairs profile)).Reachable v root := by
    obtain ⟨u, erased, edge⟩ := v.property.2
    exact neighbor_to_root R₀ d geometry degree pairs profile disjoint u erased v edge
  exact ⟨fun x y => (reaches x).trans (reaches y).symm⟩

/-- The path theorem supplies precisely the geometric boundary guard
required by the simultaneous retained-carrier operation. -/
theorem occurrence_boundary (even : Even (n + 5))
    (disjoint : ∀ i ∈ pairs, i + 1 ∉ pairs) :
    (G.induce {x | x ∉ (LocalMatchedWheel.occurrence R₀ d geometry degree
      pairs profile even disjoint).cluster ∧
        ∃ y ∈ (LocalMatchedWheel.occurrence R₀ d geometry degree
          pairs profile even disjoint).cluster, G.Adj y x}).Connected := by
  have same : {x | x ∉ (LocalMatchedWheel.occurrence R₀ d geometry degree
      pairs profile even disjoint).cluster ∧
        ∃ y ∈ (LocalMatchedWheel.occurrence R₀ d geometry degree
          pairs profile even disjoint).cluster, G.Adj y x} =
      boundary R₀ d geometry degree pairs profile := by
    ext x
    simp only [LocalMatchedWheel.occurrence_cluster_iff, boundary, Set.mem_ofPred_eq, q]
  rw [same]
  exact connected R₀ d geometry degree pairs profile disjoint

end
end FourColor.LocalWheelOpenBoundary
