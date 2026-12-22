import MettapediaFourColor.ClosedFanRetainedHatRepair
import MettapediaFourColor.ClosedPairedFanConstant
import MettapediaFourColor.SingleClusterQuotient

/-!
# A closed-fan quotient retaining the final hat

Only the first alternating hats are merged with the hub and petals. The
final hat and its edge to the first hat remain outside the cluster. Every
complete quotient colouring supplies a whole exterior field, whose last
free colour is available at the common end vertex. One physical singleton
exchange then reconstructs the full parent at every positive width.
-/
namespace FourColor.ClosedFanRetainedHatQuotient

open Color SimpleGraph PairedFanReconstruction ClosedPairedFanConstant
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {W : Type*} {H : SimpleGraph W}
  (port : Fin (Size (k + 1)) → W)

def cluster : Set (Vertex W (k + 1)) :=
  {x | match x with
    | .inl v => ∃ i : Fin (k + 1), v = port (hat i.castSucc)
    | .inr _ => True}

instance [DecidableEq W] : DecidablePred (· ∈ cluster port) := by
  rintro (v | p)
  · change Decidable (∃ i : Fin (k + 1), v = port (hat i.castSucc))
    infer_instance
  · exact isTrue True.intro

abbrev ReducedVertex := SingleClusterQuotient.Vertex (cluster port)
abbrev quotient := SingleClusterQuotient.quotient (cluster port)
abbrev source := SingleClusterQuotient.source (cluster port) (graph (H := H) port)

theorem quotient_core (p : Option (Petal (k + 1))) : quotient port (.inr p) = none :=
  SingleClusterQuotient.quotient_inside (cluster port)
    (show (.inr p : Vertex W (k + 1)) ∈ cluster port from True.intro)

theorem tip_outside (injective : Function.Injective port) : .inl (port tip) ∉ cluster port := by
  rintro ⟨i,same⟩
  have value := congrArg Fin.val (injective same)
  change 0 = 2 * i.val + 1 at value
  omega

theorem free_outside (injective : Function.Injective port) (i : Fin (k + 1)) :
    .inl (port (free i)) ∉ cluster port := by
  rintro ⟨j,same⟩
  have value := congrArg Fin.val (injective same)
  change 2 * i.val + 2 = 2 * j.val + 1 at value
  omega

variable (independent : ∀ i j : Fin (k + 1),
  ¬ H.Adj (port (hat i.castSucc)) (port (hat j.castSucc)))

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

theorem source_hat (C : (source (H := H) port).Coloring Color) (i : Fin (k + 1)) :
    exteriorColor port independent C (port (hat i.castSucc)) = C none := by
  change C (quotient port (.inl (port (hat i.castSucc)))) = C none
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
    (C : (source (H := H) port).Coloring Color) (i : Fin (k + 1)) :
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

theorem source_last_hat (injective : Function.Injective port)
    (C : (source (H := H) port).Coloring Color) :
    exteriorColor port independent C (port (hat (Fin.last (k + 1)))) ≠ C none := by
  have outside : .inl (port (hat (Fin.last (k + 1)))) ∉ cluster port := by
    rintro ⟨i,same⟩
    have value := congrArg Fin.val (injective same)
    change 2 * (k + 1) + 1 = 2 * i.val + 1 at value
    have := i.isLt
    omega
  let i : Fin (k + 1) := Fin.last k
  have different : quotient port (.inl (port (hat (Fin.last (k + 1))))) ≠
      quotient port (.inr (some (i,true))) := by
    rw [quotient_core]
    exact fun same => outside
      ((SingleClusterQuotient.quotient_none (cluster port) _).mp same)
  have edge : (graph (H := H) port).Adj
      (.inl (port (hat (Fin.last (k + 1))))) (.inr (some (i,true))) := by
    exact Or.inl rfl
  have proper := C.valid (SimpleGraph.map_adj_apply' edge different)
  change C (quotient port (.inl (port (hat (Fin.last (k + 1)))))) ≠
    C (quotient port (.inr (some (i,true)))) at proper
  rw [quotient_core] at proper
  exact proper

theorem reconstruct (injective : Function.Injective port)
    (tipEdge : H.Adj (port tip) (port (hat (Fin.last (k + 1)))))
    (lastEdge : H.Adj (port (free (Fin.last k))) (port (hat (Fin.last (k + 1)))))
    (star : ∀ v, H.Adj (port tip) v → v = port (hat 0) ∨
      v = port (hat (Fin.last (k + 1))))
    (C : (source (H := H) port).Coloring Color) :
    ∃ D : H.Coloring Color, ∃ h : History (exteriorColor port independent C) D,
      h.length ≤ 1 ∧ ∃ full : (graph (H := H) port).Coloring Color,
        ∀ v, full (.inl v) = D v := by
  let E := exteriorColor port independent C
  apply ClosedFanRetainedHatRepair.repair (port tip) (port ∘ hat) (port ∘ free)
    star E (C none) (E (port (hat (Fin.last (k + 1)))))
    (source_tip port independent injective C) (E.valid tipEdge)
    (source_last_hat port independent injective C)
    (source_hat port independent C) rfl
    (source_free port independent injective C (Fin.last k)) (E.valid lastEdge)

theorem strict_darts [Finite W] :
    Nat.card {d : (graph (H := H) port).Dart // QuotientDartGeometry.keep (quotient port) d} <
      Nat.card (graph (H := H) port).Dart := by
  let i : Fin (k + 1) := 0
  let edge : (graph (H := H) port).Dart := ⟨(.inr none,.inr (some (i,false))),True.intro⟩
  apply QuotientDartGeometry.strict_darts (quotient port) edge
  change quotient port (.inr none) = quotient port (.inr (some (i,false)))
  rw [quotient_core,quotient_core]

theorem cluster_connected : ((graph (H := H) port).induce (cluster port)).Connected := by
  let hub : cluster port := ⟨.inr none,True.intro⟩
  have core (p : Option (Petal (k + 1))) :
      ((graph (H := H) port).induce (cluster port)).Reachable hub ⟨.inr p,True.intro⟩ := by
    cases p with
    | none => exact .refl _
    | some p => exact (show ((graph (H := H) port).induce (cluster port)).Adj
        hub ⟨.inr (some p),True.intro⟩ from True.intro).reachable
  have reaches (v : cluster port) :
      ((graph (H := H) port).induce (cluster port)).Reachable hub v := by
    rcases v with ⟨w | p,hw⟩
    · obtain ⟨i,rfl⟩ := hw
      have edge : (graph (H := H) port).Adj
          (.inr (some (i,false))) (.inl (port (hat i.castSucc))) := Or.inl rfl
      exact (core (some (i,false))).trans
        (show ((graph (H := H) port).induce (cluster port)).Adj
          ⟨.inr (some (i,false)),True.intro⟩
          ⟨.inl (port (hat i.castSucc)),⟨i,rfl⟩⟩ from edge).reachable
    · exact core p
  let : Nonempty (cluster port) := ⟨hub⟩
  exact ⟨fun v w => (reaches v).symm.trans (reaches w)⟩

theorem crosses (injective : Function.Injective port) :
    ∃ v ∈ cluster port, ∃ w ∉ cluster port, (graph (H := H) port).Adj v w :=
  ⟨.inr none,True.intro,.inl (port tip),tip_outside port injective,Or.inl rfl⟩

end
end FourColor.ClosedFanRetainedHatQuotient
