import MettapediaFourColor.ClosedPairedFanRepair
import MettapediaFourColor.SingleClusterQuotient

/-!
# A literal smaller quotient supplies the closed-fan repair field

The hub, paired petals and independent alternating hats form one connected
cluster. Every other vertex keeps its label. Any complete proper quotient
colouring supplies the whole source of the uniform repair, and the result
is a complete parent colouring after at most one actual exterior exchange.
The independence requirement retains every exterior edge; adjacent end
hats therefore require a different operation.
-/
namespace FourColor.ClosedPairedFanQuotient

open Color SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable

variable {m : ℕ} {W : Type*} {H : SimpleGraph W}
  (many : 2 ≤ m) (port : Fin (Size m) → W)

def cluster : Set (Vertex W m) :=
  {x | match x with
    | .inl v => ∃ i : Fin (m + 1), v = port (hat i)
    | .inr _ => True}

instance [DecidableEq W] : DecidablePred (· ∈ cluster port) := by
  rintro (v | p)
  · change Decidable (∃ i : Fin (m + 1), v = port (hat i))
    infer_instance
  · exact isTrue True.intro

abbrev ReducedVertex := SingleClusterQuotient.Vertex (cluster port)
abbrev quotient := SingleClusterQuotient.quotient (cluster port)
abbrev source := SingleClusterQuotient.source (cluster port) (graph (H := H) port)

theorem quotient_core (p : Option (Petal m)) : quotient port (.inr p) = none :=
  SingleClusterQuotient.quotient_inside (cluster port)
    (show (.inr p : Vertex W m) ∈ cluster port from True.intro)

theorem tip_outside (injective : Function.Injective port) : .inl (port tip) ∉ cluster port := by
  rintro ⟨i,same⟩
  have value := congrArg Fin.val (injective same)
  change 0 = 2 * i.val + 1 at value
  omega

theorem free_outside (injective : Function.Injective port) (i : Fin m) :
    .inl (port (free i)) ∉ cluster port := by
  rintro ⟨j,same⟩
  have value := congrArg Fin.val (injective same)
  change 2 * i.val + 2 = 2 * j.val + 1 at value
  omega

variable (independent : ∀ i j : Fin (m + 1), ¬ H.Adj (port (hat i)) (port (hat j)))

def exteriorColor (C : (source (H := H) port).Coloring Color) : H.Coloring Color :=
  .mk (fun v => C (quotient port (.inl v))) (by
    intro v w edge same
    by_cases equal : quotient port (.inl v) = quotient port (.inl w)
    · rcases (SingleClusterQuotient.quotient_eq (cluster port)).mp equal with eq | ⟨hv,hw⟩
      · exact edge.ne (Sum.inl.inj eq)
      · obtain ⟨i,rfl⟩ := hv
        obtain ⟨j,rfl⟩ := hw
        exact independent i j edge
    · exact C.valid (SimpleGraph.map_adj_apply'
        (show (graph (H := H) port).Adj (.inl v) (.inl w) from edge) equal) same)

theorem source_hat (C : (source (H := H) port).Coloring Color) (i : Fin (m + 1)) :
    exteriorColor port independent C (port (hat i)) = C none := by
  change C (quotient port (.inl (port (hat i)))) = C none
  exact congrArg C (SingleClusterQuotient.quotient_inside (cluster port) ⟨i,rfl⟩)

theorem source_tip (injective : Function.Injective port)
    (C : (source (H := H) port).Coloring Color) :
    exteriorColor port independent C (port tip) ≠ C none := by
  have different : quotient port (.inl (port tip)) ≠ quotient port (.inr none) := by
    rw [quotient_core]
    exact fun same => tip_outside port injective
      ((SingleClusterQuotient.quotient_none (cluster port) _).mp same)
  have edge : (graph (H := H) port).Adj (.inl (port tip)) (.inr none) := Or.inl rfl
  have proper := C.valid (SimpleGraph.map_adj_apply' edge different)
  change C (quotient port (.inl (port tip))) ≠ C (quotient port (.inr none)) at proper
  rw [quotient_core] at proper
  exact proper

theorem source_free (injective : Function.Injective port)
    (C : (source (H := H) port).Coloring Color) (i : Fin m) :
    exteriorColor port independent C (port (free i)) ≠ C none := by
  have different : quotient port (.inl (port (free i))) ≠
      quotient port (.inr (some (i,false))) := by
    rw [quotient_core]
    exact fun same => free_outside port injective i
      ((SingleClusterQuotient.quotient_none (cluster port) _).mp same)
  have edge : (graph (H := H) port).Adj (.inl (port (free i)))
      (.inr (some (i,false))) := Or.inr (Or.inl rfl)
  have proper := C.valid (SimpleGraph.map_adj_apply' edge different)
  change C (quotient port (.inl (port (free i)))) ≠
    C (quotient port (.inr (some (i,false)))) at proper
  rw [quotient_core] at proper
  exact proper

include many in
theorem reconstruct (injective : Function.Injective port)
    (separate : KempeBoundaryOrder.Separation (H := H) (α := Color) port)
    (extra : W) (edge : H.Adj (port tip) extra)
    (star : ∀ v, H.Adj (port tip) v → v = port (hat (0 : Fin (m + 1))) ∨
      v = port (hat (⟨m, by omega⟩ : Fin (m + 1))) ∨ v = extra)
    (C : (source (H := H) port).Coloring Color) :
    ∃ D : H.Coloring Color, ∃ h : History (exteriorColor port independent C) D,
      h.length ≤ 1 ∧ ∃ full : (graph (H := H) port).Coloring Color,
        ∀ v, full (.inl v) = D v :=
  ClosedPairedFanRepair.repair many port separate extra edge star
    (exteriorColor port independent C) (C none) (source_tip port independent injective C)
    (source_hat port independent C) (source_free port independent injective C)

include many in
theorem strict_darts [Finite W] :
    Nat.card {d : (graph (H := H) port).Dart // QuotientDartGeometry.keep (quotient port) d} <
      Nat.card (graph (H := H) port).Dart := by
  let i : Fin m := ⟨0,by omega⟩
  let edge : (graph (H := H) port).Dart := ⟨(.inr none,.inr (some (i,false))),True.intro⟩
  apply QuotientDartGeometry.strict_darts (quotient port) edge
  change quotient port (.inr none) = quotient port (.inr (some (i,false)))
  rw [quotient_core,quotient_core]

include many in
theorem cluster_connected : ((graph (H := H) port).induce (cluster port)).Connected := by
  let hub : cluster port := ⟨.inr none,True.intro⟩
  have core (p : Option (Petal m)) :
      ((graph (H := H) port).induce (cluster port)).Reachable hub ⟨.inr p,True.intro⟩ := by
    cases p with
    | none => exact .refl _
    | some p => exact (show ((graph (H := H) port).induce (cluster port)).Adj
        hub ⟨.inr (some p),True.intro⟩ from True.intro).reachable
  have reaches (v : cluster port) :
      ((graph (H := H) port).induce (cluster port)).Reachable hub v := by
    rcases v with ⟨w | p,hw⟩
    · obtain ⟨i,rfl⟩ := hw
      by_cases last : i.val = m
      · let j : Fin m := ⟨m-1,by omega⟩
        have same : j.succ = i := Fin.ext (by dsimp [j]; omega)
        have edge : (graph (H := H) port).Adj
            (.inr (some (j,true))) (.inl (port (hat i))) := by
          change port (hat i) ∈
            attachments (port tip) (port tip) (port ∘ hat) (port ∘ free) (j,true)
          exact Or.inl (congrArg port (congrArg hat same.symm))
        exact (core (some (j,true))).trans
          (show ((graph (H := H) port).induce (cluster port)).Adj
            ⟨.inr (some (j,true)),True.intro⟩ ⟨.inl (port (hat i)),⟨i,rfl⟩⟩ from edge).reachable
      · let j : Fin m := ⟨i.val,by have := i.isLt; omega⟩
        have same : j.castSucc = i := Fin.ext rfl
        have edge : (graph (H := H) port).Adj (.inr (some (j,false))) (.inl (port (hat i))) := by
          exact Or.inl (congrArg port (congrArg hat same.symm))
        exact (core (some (j,false))).trans
          (show ((graph (H := H) port).induce (cluster port)).Adj
            ⟨.inr (some (j,false)),True.intro⟩ ⟨.inl (port (hat i)),⟨i,rfl⟩⟩ from edge).reachable
    · exact core p
  let : Nonempty (cluster port) := ⟨hub⟩
  exact ⟨fun v w => (reaches v).symm.trans (reaches w)⟩

theorem crosses (injective : Function.Injective port) :
    ∃ v ∈ cluster port, ∃ w ∉ cluster port, (graph (H := H) port).Adj v w :=
  ⟨.inr none,True.intro,.inl (port tip),tip_outside port injective,Or.inl rfl⟩

end
end FourColor.ClosedPairedFanQuotient
