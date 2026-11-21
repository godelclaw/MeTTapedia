import MettapediaFourColor.ClosedPairedFanPath
import MettapediaFourColor.KempeBoundaryOrder

/-!
# One whole-component exchange repairs a constant closed fan

The two ends of the petal path are the same actual retained vertex.
If a free-port component separates from that vertex or another free port,
switching it supplies the direct paired-path criterion. Otherwise planar
separation isolates the second hat from every other hat in the
complementary pair. Switching that actual component supplies the explicit
arbitrary-width reconstruction. No exterior component is chosen marginally.
-/
namespace FourColor.ClosedPairedFanConstant

open Color SimpleGraph PairedFanReconstruction
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

abbrev Size (m : ℕ) := 2 * m + 2
def tip {m : ℕ} : Fin (Size m) := ⟨0,by unfold Size; omega⟩
def hat {m : ℕ} (i : Fin (m + 1)) : Fin (Size m) :=
  ⟨2 * i.val + 1,by have := i.isLt; unfold Size; omega⟩
def free {m : ℕ} (i : Fin m) : Fin (Size m) :=
  ⟨2 * i.val + 2,by have := i.isLt; unfold Size; omega⟩

variable {m : ℕ} {W : Type*} {H : SimpleGraph W}
  (many : 2 ≤ m) (port : Fin (Size m) → W)

abbrev graph := target H (port tip) (port tip) (port tip) (port ∘ hat) (port ∘ free)

def Complete (C : H.Coloring Color) : Prop :=
  ∃ F : (graph (H := H) port).Coloring Color, ∀ v, F (.inl v) = C v

private theorem inactive (C : H.Coloring Color) (a b : Color)
    (K : (C.bicoloredSubgraph a b).ConnectedComponent) (v : W)
    (ha : C v ≠ a) (hb : C v ≠ b) : v ∉ C.kempeComponentSet a b K := by
  intro member
  exact (C.mem_bicoloredSet_of_mem_kempeComponentSet member).elim ha hb

include many in
theorem repair
    (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
    (C : H.Coloring Color) (atTip : C (port tip) = c2)
    (atHat : ∀ i, C (port (hat i)) = c0)
    (atFree : ∀ i, C (port (free i)) = c1) :
    ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete port D := by
  classical
  let first : Fin m := ⟨0,by omega⟩
  let second : Fin m := ⟨1,by omega⟩
  let middle : Fin (m + 1) := ⟨1,by omega⟩
  let K := (C.bicoloredSubgraph c1 c2).connectedComponentMk
    ⟨port (free first),Or.inl (atFree first)⟩
  have root : port (free first) ∈ C.kempeComponentSet c1 c2 K :=
    C.mem_kempeComponentSet_self _
  have direct (good : port tip ∉ C.kempeComponentSet c1 c2 K ∨
      ∃ i, port (free i) ∉ C.kempeComponentSet c1 c2 K) :
      ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧ Complete port D := by
    let D := C.swapOnKempeComponent c1 c2 K
    have dt : D (port tip) = c1 ∨ D (port tip) = c2 := by
      change (if port tip ∈ C.kempeComponentSet c1 c2 K then
        Equiv.swap c1 c2 (C (port tip)) else C (port tip)) = c1 ∨
        (if port tip ∈ C.kempeComponentSet c1 c2 K then
          Equiv.swap c1 c2 (C (port tip)) else C (port tip)) = c2
      rw [atTip]
      split_ifs <;> decide
    have dh (i) : D (port (hat i)) = c0 := by
      rw [show D (port (hat i)) = C (port (hat i)) from
        C.swapOnKempeComponent_apply_of_not_mem
          (inactive C c1 c2 K _ (by rw [atHat]; decide) (by rw [atHat]; decide)),atHat]
    have dq (i) : D (port (free i)) ≠ c0 := by
      change (if port (free i) ∈ C.kempeComponentSet c1 c2 K then
        Equiv.swap c1 c2 (C (port (free i))) else C (port (free i))) ≠ c0
      rw [atFree]
      split_ifs <;> decide
    have reset : ∃ i, D (port (free i)) = D (port tip) := by
      by_cases hit : port tip ∈ C.kempeComponentSet c1 c2 K
      · obtain ⟨i,avoid⟩ := good.resolve_left (fun absent => absent hit)
        refine ⟨i,?_⟩
        rw [show D (port (free i)) = C (port (free i)) from
          C.swapOnKempeComponent_apply_of_not_mem avoid,atFree]
        rw [show D (port tip) = Equiv.swap c1 c2 (C (port tip)) from
          C.swapOnKempeComponent_apply_of_mem hit,atTip]
        rfl
      · refine ⟨first,?_⟩
        rw [show D (port tip) = C (port tip) from
          C.swapOnKempeComponent_apply_of_not_mem hit,atTip]
        rw [show D (port (free first)) = Equiv.swap c1 c2 (C (port (free first))) from
          C.swapOnKempeComponent_apply_of_mem root,atFree]
        rfl
    have complete : Complete port D := by
      apply (PairedFanReconstruction.reconstruct_iff H (port tip) (port tip) (port tip)
        (port ∘ hat) (port ∘ free) (by omega) D c0
        (by rcases dt with h | h <;> rw [h] <;> decide)
        (by rcases dt with h | h <;> rw [h] <;> decide)
        (by rcases dt with h | h <;> rw [h] <;> decide) dh dq).mpr
      exact Or.inr reset
    exact ⟨D,.cons (.switch C c1 c2 K) (.refl D),rfl,complete⟩
  by_cases hit : port tip ∈ C.kempeComponentSet c1 c2 K
  · by_cases all : ∀ i, port (free i) ∈ C.kempeComponentSet c1 c2 K
    · let L := (C.bicoloredSubgraph c0 c3).connectedComponentMk
        ⟨port (hat middle),Or.inl (atHat middle)⟩
      have middleRoot : port (hat middle) ∈ C.kempeComponentSet c0 c3 L :=
        C.mem_kempeComponentSet_self _
      have avoid (i : Fin (m + 1)) (different : i.val ≠ 1) :
          port (hat i) ∉ C.kempeComponentSet c0 c3 L := by
        by_cases zero : i.val = 0
        · intro member
          exact separate C c1 c2 c0 c3 (by decide +kernel) K L
            tip (hat i) (free first) (hat middle)
            (by change 0 < 2 * i.val + 1; omega)
            (by change 2 * i.val + 1 < 2 * first.val + 2; dsimp [first]; omega)
            (by change 2 * first.val + 2 < 2 * middle.val + 1; dsimp [first,middle]; omega)
            hit root member middleRoot
        · exact separate C c1 c2 c0 c3 (by decide +kernel) K L
            (free first) (hat middle) (free second) (hat i)
            (by change 2 * first.val + 2 < 2 * middle.val + 1; dsimp [first,middle]; omega)
            (by change 2 * middle.val + 1 < 2 * second.val + 2; dsimp [middle,second]; omega)
            (by change 2 * second.val + 2 < 2 * i.val + 1; dsimp [second]; omega)
            root (all second) middleRoot
      let D := C.swapOnKempeComponent c0 c3 L
      have dt : D (port tip) = c2 := by
        rw [show D (port tip) = C (port tip) from
          C.swapOnKempeComponent_apply_of_not_mem
            (inactive C c0 c3 L _ (by rw [atTip]; decide) (by rw [atTip]; decide)),atTip]
      have dq (i) : D (port (free i)) = c1 := by
        rw [show D (port (free i)) = C (port (free i)) from
          C.swapOnKempeComponent_apply_of_not_mem
            (inactive C c0 c3 L _ (by rw [atFree]; decide) (by rw [atFree]; decide)),atFree]
      have dh (i) : D (port (hat i)) = ClosedPairedFanPath.hatValue i := by
        by_cases same : i.val = 1
        · have equal : i = middle := Fin.ext same
          subst i
          rw [show D (port (hat middle)) = Equiv.swap c0 c3 (C (port (hat middle))) from
            C.swapOnKempeComponent_apply_of_mem middleRoot,atHat]
          rfl
        · rw [show D (port (hat i)) = C (port (hat i)) from
            C.swapOnKempeComponent_apply_of_not_mem (avoid i same),atHat]
          simp only [ClosedPairedFanPath.hatValue,same,ite_false]
      let full := ClosedPairedFanPath.reconstruct many H (port tip) (port ∘ hat)
        (port ∘ free) D dt dh dq
      exact ⟨D,.cons (.switch C c0 c3 L) (.refl D),rfl,full,fun _ => rfl⟩
    · push Not at all
      exact direct (Or.inr all)
  · exact direct (Or.inl hit)

end
end FourColor.ClosedPairedFanConstant
