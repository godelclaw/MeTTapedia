import MettapediaFourColor.FanHatTransitionRepair
import MettapediaFourColor.FanMajorityBranch
import MettapediaFourColor.FacialComponentBoundary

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

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {data : Data G}

/-- Geometry supplies one physical switch for every constant-fourth source
and every positive number of petal pairs. -/
theorem repair (s : FacialComponentBoundary.Collar H data (Size (k + 1)))
    (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (C : H.Coloring Color) (source : ∀ i, C (s.port i) = boundary i) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete s.port D := by
  classical
  have ha : C (s.port a) = c2 := by rw [source,boundary_a]
  have hb : C (s.port b) = c1 := by rw [source,boundary_b]
  have hc : C (s.port c) = c2 := by rw [source,boundary_c]
  have hh (i : Fin (k + 2)) : C (s.port (hat i)) = c0 := by rw [source,boundary_hat]
  have hq (i : Fin (k + 1)) : C (s.port (free i)) = c3 := by rw [source,boundary_free]
  let K := (C.bicoloredSubgraph c0 c1).connectedComponentMk
    ⟨s.port (hat 0),Or.inl (hh 0)⟩
  have root : s.port (hat 0) ∈ C.kempeComponentSet c0 c1 K := C.mem_kempeComponentSet_self _
  by_cases all_hats : ∀ i : Fin (k + 2), s.port (hat i) ∈ C.kempeComponentSet c0 c1 K
  · let L := (C.bicoloredSubgraph c2 c3).connectedComponentMk
      ⟨s.port (free 0),Or.inr (hq 0)⟩
    have root_free : s.port (free 0) ∈ C.kempeComponentSet c2 c3 L :=
      C.mem_kempeComponentSet_self _
    have avoid_a : s.port a ∉ C.kempeComponentSet c2 c3 L := by
      intro hit
      exact s.complementary cyclic connected planar C c2 c3 c0 c1
        (by decide +kernel) L K a (hat 0) (free 0) (hat 1)
        (by change (0 : ℕ) < 3; decide) (by change (3 : ℕ) < 4; decide)
        (by change (4 : ℕ) < 5; decide) hit root_free (all_hats 0) (all_hats 1)
    have avoid_c : s.port c ∉ C.kempeComponentSet c2 c3 L := by
      intro hit
      exact s.complementary cyclic connected planar C c2 c3 c0 c1
        (by decide +kernel) L K c (hat 0) (free 0) (hat 1)
        (by change (2 : ℕ) < 3; decide) (by change (3 : ℕ) < 4; decide)
        (by change (4 : ℕ) < 5; decide) hit root_free (all_hats 0) (all_hats 1)
    let D := C.swapOnKempeComponent c2 c3 L
    have da : D (s.port a) = c2 := by
      rw [show D (s.port a) = C (s.port a) from C.swapOnKempeComponent_apply_of_not_mem avoid_a,ha]
    have db : D (s.port b) = c1 := by
      rw [show D (s.port b) = C (s.port b) from C.swapOnKempeComponent_apply_of_not_mem
        (inactive C c2 c3 L _ (by rw [hb]; decide) (by rw [hb]; decide)),hb]
    have dc : D (s.port c) = c2 := by
      rw [show D (s.port c) = C (s.port c) from C.swapOnKempeComponent_apply_of_not_mem avoid_c,hc]
    have dh (i : Fin (k + 2)) : D (s.port (hat i)) = c0 := by
      rw [show D (s.port (hat i)) = C (s.port (hat i)) from
        C.swapOnKempeComponent_apply_of_not_mem
          (inactive C c2 c3 L _ (by rw [hh]; decide) (by rw [hh]; decide)),hh]
    have dq (i : Fin (k + 1)) : D (s.port (free i)) ≠ c0 := by
      change (if s.port (free i) ∈ C.kempeComponentSet c2 c3 L then
        Equiv.swap c2 c3 (C (s.port (free i))) else C (s.port (free i))) ≠ c0
      rw [hq]
      split_ifs <;> decide
    have first_free : D (s.port (free 0)) = c2 := by
      rw [show D (s.port (free 0)) = Equiv.swap c2 c3 (C (s.port (free 0))) from
        C.swapOnKempeComponent_apply_of_mem root_free,hq]
      rfl
    have complete : Complete s.port D := by
      apply (PairedFanReconstruction.reconstruct_iff H (s.port a) (s.port b) (s.port c)
        (s.port ∘ hat) (s.port ∘ free) (by omega) D c0
        (by rw [da]; decide) (by rw [db]; decide) (by rw [dc]; decide) dh dq).mpr
      exact Or.inr ⟨0,by change D (s.port (free 0)) = D (s.port a); rw [first_free,da]⟩
    exact ⟨D,.cons (.switch C c2 c3 L) (.refl D),rfl,complete⟩
  · push Not at all_hats
    obtain ⟨i,avoid⟩ := all_hats
    let D := C.swapOnKempeComponent c0 c1 K
    have da : D (s.port a) = c2 := by
      rw [show D (s.port a) = C (s.port a) from C.swapOnKempeComponent_apply_of_not_mem
        (inactive C c0 c1 K _ (by rw [ha]; decide) (by rw [ha]; decide)),ha]
    have db : D (s.port b) = c0 ∨ D (s.port b) = c1 := by
      change (if s.port b ∈ C.kempeComponentSet c0 c1 K then
        Equiv.swap c0 c1 (C (s.port b)) else C (s.port b)) = c0 ∨
        (if s.port b ∈ C.kempeComponentSet c0 c1 K then
          Equiv.swap c0 c1 (C (s.port b)) else C (s.port b)) = c1
      rw [hb]
      split_ifs <;> decide
    have dc : D (s.port c) = c2 := by
      rw [show D (s.port c) = C (s.port c) from C.swapOnKempeComponent_apply_of_not_mem
        (inactive C c0 c1 K _ (by rw [hc]; decide) (by rw [hc]; decide)),hc]
    have dh (j : Fin (k + 2)) : D (s.port (hat j)) = c0 ∨ D (s.port (hat j)) = c1 := by
      change (if s.port (hat j) ∈ C.kempeComponentSet c0 c1 K then
        Equiv.swap c0 c1 (C (s.port (hat j))) else C (s.port (hat j))) = c0 ∨
        (if s.port (hat j) ∈ C.kempeComponentSet c0 c1 K then
          Equiv.swap c0 c1 (C (s.port (hat j))) else C (s.port (hat j))) = c1
      rw [hh]
      split_ifs <;> decide
    have dq (j : Fin (k + 1)) : D (s.port (free j)) = c3 := by
      rw [show D (s.port (free j)) = C (s.port (free j)) from
        C.swapOnKempeComponent_apply_of_not_mem
          (inactive C c0 c1 K _ (by rw [hq]; decide) (by rw [hq]; decide)),hq]
    have first_hat : D (s.port (hat 0)) = c1 := by
      rw [show D (s.port (hat 0)) = Equiv.swap c0 c1 (C (s.port (hat 0))) from
        C.swapOnKempeComponent_apply_of_mem root,hh]
      rfl
    have other_hat : D (s.port (hat i)) = c0 := by
      rw [show D (s.port (hat i)) = C (s.port (hat i)) from
        C.swapOnKempeComponent_apply_of_not_mem avoid,hh]
    obtain ⟨j,different⟩ := FanHatTransitionRepair.exists_transition
      (fun j => D (s.port (hat j))) ⟨i,by rw [other_hat,first_hat]; decide⟩
    let F := FanHatTransitionRepair.reconstruct H (s.port a) (s.port b) (s.port c)
      (s.port ∘ hat) (s.port ∘ free) D da db dc dh dq j different
    exact ⟨D,.cons (.switch C c0 c1 K) (.refl D),rfl,F,fun _ => rfl⟩

end
end FourColor.FanConstantFourthRepair
