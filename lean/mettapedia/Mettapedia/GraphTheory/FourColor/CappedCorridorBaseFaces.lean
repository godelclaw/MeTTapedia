import Mettapedia.GraphTheory.FourColor.CappedCorridorGeometry

/-!
# The facial cycles of the twenty-vertex capped corridor base

The sixty literal darts have facial period five, and the five successive
darts at each starting dart are distinct. The general orbit-count theorem
therefore gives twelve faces. Cubicity, connectedness and bridge-freedom
are structural; only this fixed small facial period is checked finitely.
-/

namespace Mettapedia.GraphTheory.FourColor.CappedCorridor

open GoertzelV24OpenTangleComposition GoertzelV24CompositeSeamMultigraph
open GoertzelV24CompositeSphericity GoertzelV24StellarEuler
open GoertzelV24PermutationOrbitSurgery GoertzelV24FaceOrbitIncidence
open SerialTangleSmallCutTransfer ZigzagRing GoertzelV24TwoEdgeCutMinimality
open OpenTangleReplacementEuler OpenTangleRewireFaces GoertzelV24RotationSpliceConstructor

noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev BaseDart := MatchedSeam.Dart (CapInterior 5 ⊕ Dart 5)
  (CapBoundary 5) (Fin 5 ⊕ Fin 5)

def basePhi : Equiv.Perm BaseDart :=
  compositePhi (caps 5 (by omega)) (asOpen (ring 5)) (Equiv.refl _)

local instance baseDartDecidableEq : DecidableEq BaseDart :=
  inferInstanceAs (DecidableEq
    ((((Fin 5 × Bool) ⊕ (Fin 5 × Bool)) ⊕ ((Fin 5 × Bool) ⊕ (Fin 5 × Bool))) ⊕
      ((Fin 5 ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin 5))))

theorem base_dart_count : Fintype.card BaseDart = 60 := by decide +kernel

theorem base_return_five (d : BaseDart) : (basePhi ^ 5) d = d := by
  have h : ∀ d : BaseDart, (basePhi ^ 5) d = d := by decide +kernel
  exact h d

theorem base_five_distinct (d : BaseDart) :
    Function.Injective (fun i : Fin 5 => (basePhi ^ i.val) d) := by
  have h : ∀ (d : BaseDart) (i j : Fin 5),
      (basePhi ^ i.val) d = (basePhi ^ j.val) d → i = j := by decide +kernel
  exact h d

private theorem base_pow_reduce (n : ℕ) : basePhi ^ n = basePhi ^ (n % 5) := by
  have period : basePhi ^ 5 = 1 := by ext d; exact base_return_five d
  calc
    basePhi ^ n = basePhi ^ (n % 5 + 5 * (n / 5)) :=
      congrArg (fun m : ℕ => basePhi ^ m) (Nat.mod_add_div n 5).symm
    _ = basePhi ^ (n % 5) := by rw [pow_add, pow_mul, period, one_pow, mul_one]

private theorem base_fibre_mem (d x : BaseDart) :
    x ∈ Finset.univ.image (fun i : Fin 5 => (basePhi ^ i.val) d) ↔
      basePhi.SameCycle x d := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (Equiv.Perm.SameCycle.refl basePhi d).pow_left
  · intro h
    obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
    refine ⟨⟨n % 5, Nat.mod_lt _ (by decide)⟩, Finset.mem_univ _, ?_⟩
    exact (congrArg (fun p : Equiv.Perm BaseDart => p d) (base_pow_reduce n)).symm.trans hn

theorem base_face_count : orbitCount basePhi = 12 := by
  have h := card_eq_mul_orbitCount (k := 5)
    (fun d : BaseDart => Finset.univ.image (fun i : Fin 5 => (basePhi ^ i.val) d))
    base_fibre_mem (fun d => by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_image_of_injective (Finset.univ : Finset (Fin 5)) (base_five_distinct d))
  rw [base_dart_count] at h
  omega

theorem base_euler :
    compositeEuler (caps 5 (by omega)) (asOpen (ring 5)) (Equiv.refl _) = 2 := by
  let RS := (caps 5 (by omega)).composeRotationSystem (asOpen (ring 5)) (Equiv.refl _)
  have hf : Fintype.card (OrbitFace RS) = 12 := by
    rw [← orbitCount_phi_eq_card_orbitFace]
    exact base_face_count
  have hd : Fintype.card RS.D = 60 := base_dart_count
  have he := two_mul_card_edge RS
  rw [hd] at he
  rw [← Nat.card_eq_fintype_card] at he
  have he' : Nat.card
      (compositeDarts (caps 5 (by omega)) (asOpen (ring 5)) (Equiv.refl _)).Edge = 30 := by
    change 2 * Nat.card
      (compositeDarts (caps 5 (by omega)) (asOpen (ring 5)) (Equiv.refl _)).Edge = 60 at he
    omega
  rw [← Nat.card_eq_fintype_card] at hf
  have hf' : Nat.card (OrbitFace
      (compositeRS (caps 5 (by omega)) (asOpen (ring 5)) (Equiv.refl _))) = 12 := hf
  have hv : Nat.card (CapVertex 5 ⊕ Vtx 5) = 20 := by
    simp [CapVertex, Vtx, Nat.card_sum, Nat.card_fin]
  unfold compositeEuler
  simp only [← Nat.card_eq_fintype_card]
  rw [hv, he', hf']
  norm_num

theorem base_class : BridgelessSphericalCubicMapData
    ((caps 5 (by omega)).composeRotationSystem (asOpen (ring 5)) (Equiv.refl _)) := by
  have hc := base_connected_bridgeless 5 (by omega)
  exact {
    spherical := { cubic := base_isCubic 5 (by omega), euler := base_euler }
    primalConnected := hc.1
    vertexRotationCyclic := base_rotationCyclic 5 (by omega)
    edgeBridgeFree := hc.2 }

end
end Mettapedia.GraphTheory.FourColor.CappedCorridor
