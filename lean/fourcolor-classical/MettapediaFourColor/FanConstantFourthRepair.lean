import MettapediaFourColor.FanHatTransitionRepair
import MettapediaFourColor.FanMajorityBranch
import MettapediaFourColor.KempeBoundaryOrder

/-!
# One actual exchange repairs the constant-fourth source

The source has equal end colours two, middle neighbour colour one, hats
zero and free ports three. At every positive width, either the component
of the first hat contains every hat, or switching it creates a nonconstant
binary hat sequence. In the first case complementary path separation
permits changing the first free port. In the second case an adjacent hat
change supplies the uniform joint path reconstruction.

Both alternatives return an actual one-step history and retain the same
complete final exterior. No boundary-matching or successful-choice premise
is imposed. This remains one source branch of the full fan reduction.
-/

namespace FourColor.FanConstantFourthRepair

open Color SimpleGraph PairedFanReconstruction FanMajorityBranch
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {k : ℕ} {W : Type*} {H : SimpleGraph W}

abbrev Port (k : ℕ) := Fin (Size (k + 1))

abbrev graph (port : Port k → W) :=
  target H (port a) (port b) (port c) (port ∘ hat) (port ∘ free)

def Complete (port : Port k → W) (C : H.Coloring Color) : Prop :=
  ∃ D : (graph (H := H) port).Coloring Color, ∀ w, D (.inl w) = C w

private theorem inactive (C : H.Coloring Color) (p q : Color)
    (K : (C.bicoloredSubgraph p q).ConnectedComponent) (v : W)
    (hp : C v ≠ p) (hq : C v ≠ q) : v ∉ C.kempeComponentSet p q K := by
  intro mem
  exact (C.mem_bicoloredSet_of_mem_kempeComponentSet mem).elim hp hq

/-- Geometry supplies one physical switch for every constant-fourth source
and every positive number of petal pairs. -/
theorem repair_of_separation (port : Port k → W)
    (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
    (C : H.Coloring Color) (source : ∀ i, C (port i) = boundary i) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete port D := by
  classical
  have ha : C (port a) = c2 := by rw [source,boundary_a]
  have hb : C (port b) = c1 := by rw [source,boundary_b]
  have hc : C (port c) = c2 := by rw [source,boundary_c]
  have hh (i : Fin (k + 2)) : C (port (hat i)) = c0 := by rw [source,boundary_hat]
  have hq (i : Fin (k + 1)) : C (port (free i)) = c3 := by rw [source,boundary_free]
  let K := (C.bicoloredSubgraph c0 c1).connectedComponentMk
    ⟨port (hat 0),Or.inl (hh 0)⟩
  have root : port (hat 0) ∈ C.kempeComponentSet c0 c1 K := C.mem_kempeComponentSet_self _
  by_cases all_hats : ∀ i : Fin (k + 2), port (hat i) ∈ C.kempeComponentSet c0 c1 K
  · let L := (C.bicoloredSubgraph c2 c3).connectedComponentMk
      ⟨port (free 0),Or.inr (hq 0)⟩
    have root_free : port (free 0) ∈ C.kempeComponentSet c2 c3 L :=
      C.mem_kempeComponentSet_self _
    have avoid_a : port a ∉ C.kempeComponentSet c2 c3 L := by
      intro hit
      exact separate C c2 c3 c0 c1
        (by decide +kernel) L K a (hat 0) (free 0) (hat 1)
        (by change (0 : ℕ) < 3; decide) (by change (3 : ℕ) < 4; decide)
        (by change (4 : ℕ) < 5; decide) hit root_free (all_hats 0) (all_hats 1)
    have avoid_c : port c ∉ C.kempeComponentSet c2 c3 L := by
      intro hit
      exact separate C c2 c3 c0 c1
        (by decide +kernel) L K c (hat 0) (free 0) (hat 1)
        (by change (2 : ℕ) < 3; decide) (by change (3 : ℕ) < 4; decide)
        (by change (4 : ℕ) < 5; decide) hit root_free (all_hats 0) (all_hats 1)
    let D := C.swapOnKempeComponent c2 c3 L
    have da : D (port a) = c2 := by
      rw [show D (port a) = C (port a) from C.swapOnKempeComponent_apply_of_not_mem avoid_a,ha]
    have db : D (port b) = c1 := by
      rw [show D (port b) = C (port b) from C.swapOnKempeComponent_apply_of_not_mem
        (inactive C c2 c3 L _ (by rw [hb]; decide) (by rw [hb]; decide)),hb]
    have dc : D (port c) = c2 := by
      rw [show D (port c) = C (port c) from C.swapOnKempeComponent_apply_of_not_mem avoid_c,hc]
    have dh (i : Fin (k + 2)) : D (port (hat i)) = c0 := by
      rw [show D (port (hat i)) = C (port (hat i)) from
        C.swapOnKempeComponent_apply_of_not_mem
          (inactive C c2 c3 L _ (by rw [hh]; decide) (by rw [hh]; decide)),hh]
    have dq (i : Fin (k + 1)) : D (port (free i)) ≠ c0 := by
      change (if port (free i) ∈ C.kempeComponentSet c2 c3 L then
        Equiv.swap c2 c3 (C (port (free i))) else C (port (free i))) ≠ c0
      rw [hq]
      split_ifs <;> decide
    have first_free : D (port (free 0)) = c2 := by
      rw [show D (port (free 0)) = Equiv.swap c2 c3 (C (port (free 0))) from
        C.swapOnKempeComponent_apply_of_mem root_free,hq]
      rfl
    have complete : Complete port D := by
      apply (PairedFanReconstruction.reconstruct_iff H (port a) (port b) (port c)
        (port ∘ hat) (port ∘ free) (by omega) D c0
        (by rw [da]; decide) (by rw [db]; decide) (by rw [dc]; decide) dh dq).mpr
      exact Or.inr ⟨0,by change D (port (free 0)) = D (port a); rw [first_free,da]⟩
    exact ⟨D,.cons (.switch C c2 c3 L) (.refl D),rfl,complete⟩
  · push Not at all_hats
    obtain ⟨i,avoid⟩ := all_hats
    let D := C.swapOnKempeComponent c0 c1 K
    have da : D (port a) = c2 := by
      rw [show D (port a) = C (port a) from C.swapOnKempeComponent_apply_of_not_mem
        (inactive C c0 c1 K _ (by rw [ha]; decide) (by rw [ha]; decide)),ha]
    have db : D (port b) = c0 ∨ D (port b) = c1 := by
      change (if port b ∈ C.kempeComponentSet c0 c1 K then
        Equiv.swap c0 c1 (C (port b)) else C (port b)) = c0 ∨
        (if port b ∈ C.kempeComponentSet c0 c1 K then
          Equiv.swap c0 c1 (C (port b)) else C (port b)) = c1
      rw [hb]
      split_ifs <;> decide
    have dc : D (port c) = c2 := by
      rw [show D (port c) = C (port c) from C.swapOnKempeComponent_apply_of_not_mem
        (inactive C c0 c1 K _ (by rw [hc]; decide) (by rw [hc]; decide)),hc]
    have dh (j : Fin (k + 2)) : D (port (hat j)) = c0 ∨ D (port (hat j)) = c1 := by
      change (if port (hat j) ∈ C.kempeComponentSet c0 c1 K then
        Equiv.swap c0 c1 (C (port (hat j))) else C (port (hat j))) = c0 ∨
        (if port (hat j) ∈ C.kempeComponentSet c0 c1 K then
          Equiv.swap c0 c1 (C (port (hat j))) else C (port (hat j))) = c1
      rw [hh]
      split_ifs <;> decide
    have dq (j : Fin (k + 1)) : D (port (free j)) = c3 := by
      rw [show D (port (free j)) = C (port (free j)) from
        C.swapOnKempeComponent_apply_of_not_mem
          (inactive C c0 c1 K _ (by rw [hq]; decide) (by rw [hq]; decide)),hq]
    have first_hat : D (port (hat 0)) = c1 := by
      rw [show D (port (hat 0)) = Equiv.swap c0 c1 (C (port (hat 0))) from
        C.swapOnKempeComponent_apply_of_mem root,hh]
      rfl
    have other_hat : D (port (hat i)) = c0 := by
      rw [show D (port (hat i)) = C (port (hat i)) from
        C.swapOnKempeComponent_apply_of_not_mem avoid,hh]
    obtain ⟨j,different⟩ := FanHatTransitionRepair.exists_transition
      (fun j => D (port (hat j))) ⟨i,by rw [other_hat,first_hat]; decide⟩
    let F := FanHatTransitionRepair.reconstruct H (port a) (port b) (port c)
      (port ∘ hat) (port ∘ free) D da db dc dh dq j different
    exact ⟨D,.cons (.switch C c0 c1 K) (.refl D),rfl,F,fun _ => rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

/-- The collar supplies the joint choice on the actual whole field. -/
theorem repair (s : FacialComponentBoundary.Collar H data (Size (k + 1)))
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (C : H.Coloring Color) (source : ∀ i, C (s.port i) = boundary i) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete s.port D :=
  repair_of_separation s.port
    (KempeBoundaryOrder.of_collar s cyclic connected planar) C source

end
end FourColor.FanConstantFourthRepair
