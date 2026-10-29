import MettapediaFourColor.FanSevenNativeRepair
import MettapediaFourColor.SingleClusterQuotient

/-!
# One literal quotient supplies the complete fan source

Contract the hub, four petals and three retained hats as one specified
cluster. Every other vertex keeps its own label. Independence of the hats
ensures that no retained exterior edge is lost as a quotient loop. Thus
every colouring of this quotient gives one complete proper exterior field,
with exactly the source constraints needed by the physical repair.

The construction removes actual darts. Its planar-carrier and ambient
occurrence obligations are separate from the witness interpretation here.
-/

namespace FourColor.FanSevenQuotient

open SimpleGraph PairedFanReconstruction FanMixedPairRepair FanSevenNativeSeparation
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

noncomputable section

variable {W : Type} {H : SimpleGraph W} (port : Fin 8 → W)

def cluster : Set (Vertex W 2)
  | .inl w => ∃ i : Fin 3, w = port (hats i)
  | .inr _ => True

instance [DecidableEq W] : DecidablePred (· ∈ cluster port) := by
  rintro (w | p)
  · change Decidable (∃ i : Fin 3, w = port (hats i))
    infer_instance
  · exact isTrue True.intro

abbrev ReducedVertex := SingleClusterQuotient.Vertex (cluster port)
abbrev quotient := SingleClusterQuotient.quotient (cluster port)
abbrev source := SingleClusterQuotient.source (cluster port) (Full (H := H) port)

theorem core_inside (v : Option (Petal 2)) : .inr v ∈ cluster port := True.intro
theorem hat_inside (i : Fin 3) : .inl (port (hats i)) ∈ cluster port := ⟨i,rfl⟩

theorem port_inside_iff (injective : Function.Injective port) (i : Fin 8) :
    .inl (port i) ∈ cluster port ↔ i = 3 ∨ i = 5 ∨ i = 7 := by
  constructor
  · rintro ⟨j,eq⟩
    have same := injective eq
    fin_cases j
    · exact Or.inl same
    · exact Or.inr (Or.inl same)
    · exact Or.inr (Or.inr same)
  · rintro (rfl | rfl | rfl)
    · exact hat_inside port 0
    · exact hat_inside port 1
    · exact hat_inside port 2

theorem contact (i : Fin 8) : ∃ v ∈ cluster port,
    (Full (H := H) port).Adj v (.inl (port i)) := by
  fin_cases i
  · exact ⟨.inr none,True.intro,Or.inl rfl⟩
  · exact ⟨.inr none,True.intro,Or.inr (Or.inl rfl)⟩
  · exact ⟨.inr none,True.intro,Or.inr (Or.inr rfl)⟩
  · exact ⟨.inr (some (0,false)),True.intro,Or.inl rfl⟩
  · exact ⟨.inr (some (0,false)),True.intro,Or.inr (Or.inl rfl)⟩
  · exact ⟨.inr (some (0,true)),True.intro,Or.inl rfl⟩
  · exact ⟨.inr (some (1,false)),True.intro,Or.inr (Or.inl rfl)⟩
  · exact ⟨.inr (some (1,true)),True.intro,Or.inl rfl⟩

variable (independent : ∀ i j : Fin 3, ¬ H.Adj (port (hats i)) (port (hats j)))

/-- Every supplied quotient field retains all proper exterior edges. -/
def exteriorColor (C : (source (H := H) port).Coloring Color) : H.Coloring Color :=
  .mk (fun w => C (quotient port (.inl w))) (by
    intro u v edge same
    by_cases labels : quotient port (.inl u) = quotient port (.inl v)
    · rcases (SingleClusterQuotient.quotient_eq (cluster port)).mp labels with eq | ⟨hu,hv⟩
      · exact edge.ne (Sum.inl.inj eq)
      · obtain ⟨i,rfl⟩ := hu
        obtain ⟨j,rfl⟩ := hv
        exact independent i j edge
    · exact C.valid (SimpleGraph.map_adj_apply'
        (show (Full (H := H) port).Adj (.inl u) (.inl v) from edge) labels) same)

theorem exteriorColor_apply (C : (source (H := H) port).Coloring Color) (w : W) :
    exteriorColor port independent C w = C (quotient port (.inl w)) := rfl

theorem source_hat (C : (source (H := H) port).Coloring Color) (i : Fin 3) :
    exteriorColor port independent C (port (hats i)) = C none := by
  change C (quotient port (.inl (port (hats i)))) = C none
  exact congrArg C (SingleClusterQuotient.quotient_inside (cluster port) (hat_inside port i))

theorem source_other (C : (source (H := H) port).Coloring Color)
    (i : Fin 8) (outside : .inl (port i) ∉ cluster port) :
    exteriorColor port independent C (port i) ≠ C none := by
  obtain ⟨v,hv,edge⟩ := contact (H := H) port i
  have first : quotient port v = none := SingleClusterQuotient.quotient_inside _ hv
  have different : quotient port v ≠ quotient port (.inl (port i)) := by
    rw [first]
    intro eq
    exact outside ((SingleClusterQuotient.quotient_none _ _).mp eq.symm)
  have ne : C (quotient port v) ≠ C (quotient port (.inl (port i))) :=
    C.valid (SimpleGraph.map_adj_apply' edge different)
  rw [first] at ne
  exact ne.symm

theorem strict_darts [Finite W] :
    Nat.card {d : (Full (H := H) port).Dart // QuotientDartGeometry.keep (quotient port) d} <
      Nat.card (Full (H := H) port).Dart := by
  let d : (Full (H := H) port).Dart :=
    ⟨(.inr none,.inr (some (0,false))),True.intro⟩
  apply QuotientDartGeometry.strict_darts (quotient port) d
  exact (SingleClusterQuotient.quotient_inside _ (core_inside port none)).trans
    (SingleClusterQuotient.quotient_inside _ (core_inside port (some (0,false)))).symm

theorem kept_iff (d : (Full (H := H) port).Dart) :
    QuotientDartGeometry.keep (quotient port) d ↔
      ¬ (d.fst ∈ cluster port ∧ d.snd ∈ cluster port) := by
  change (quotient port d.fst ≠ quotient port d.snd) ↔ _
  rw [ne_eq,SingleClusterQuotient.quotient_eq]
  simp only [d.adj.ne,false_or]

theorem cluster_connected : ((Full (H := H) port).induce (cluster port)).Connected := by
  let hub : cluster port := ⟨.inr none,True.intro⟩
  have core (p : Option (Petal 2)) :
      ((Full (H := H) port).induce (cluster port)).Reachable hub ⟨.inr p,True.intro⟩ := by
    cases p with
    | none => exact .refl _
    | some p => exact (show ((Full (H := H) port).induce (cluster port)).Adj
        hub ⟨.inr (some p),True.intro⟩ from True.intro).reachable
  have reaches (v : cluster port) :
      ((Full (H := H) port).induce (cluster port)).Reachable hub v := by
    rcases v with ⟨w | p,hw⟩
    · obtain ⟨i,rfl⟩ := hw
      let petal : Fin 3 → Petal 2 := ![(0,false),(0,true),(1,true)]
      have edge : (Full (H := H) port).Adj (.inr (some (petal i))) (.inl (port (hats i))) := by
        fin_cases i <;> exact Or.inl rfl
      have step : ((Full (H := H) port).induce (cluster port)).Adj
          ⟨.inr (some (petal i)),True.intro⟩ ⟨.inl (port (hats i)),⟨i,rfl⟩⟩ := edge
      exact (core (some (petal i))).trans step.reachable
    · exact core p
  let : Nonempty (cluster port) := ⟨hub⟩
  exact ⟨fun u v => (reaches u).symm.trans (reaches v)⟩

theorem crosses (injective : Function.Injective port) :
    ∃ v ∈ cluster port, ∃ w ∉ cluster port, (Full (H := H) port).Adj v w := by
  refine ⟨.inr none,True.intro,.inl (port 0),?_,Or.inl rfl⟩
  rw [port_inside_iff port injective]
  decide

private def liftedField (E : H.Coloring Color) (hub : Color) : Vertex W 2 → Color
  | .inl w => E w
  | .inr _ => hub

private theorem lifted_constant (E : H.Coloring Color) (hub : Color)
    (hh : ∀ i, E (port (hats i)) = hub) :
    ∀ v ∈ cluster port, liftedField E hub v = hub := by
  rintro (w | p) inside
  · obtain ⟨i,rfl⟩ := inside
    exact hh i
  · rfl

/-- An admitted whole exterior field also gives a proper literal quotient
field. This direction constructs the witness without colouring search. -/
def sourceOfExterior (E : H.Coloring Color) (hub : Color)
    (ha : E (port 0) ≠ hub) (hb : E (port 1) ≠ hub) (hc : E (port 2) ≠ hub)
    (hh : ∀ i, E (port (hats i)) = hub) (hq : ∀ i, E (port (frees i)) ≠ hub) :
    (source (H := H) port).Coloring Color :=
  SingleClusterQuotient.colouringOfField (cluster port) (Full (H := H) port) hub
    (liftedField E hub) (lifted_constant port E hub hh) (by
      rintro (u | (_ | ⟨i,l⟩)) (v | (_ | ⟨j,r⟩)) edge
      · exact Or.inl (E.valid edge)
      · rcases edge with rfl | rfl | rfl
        · exact Or.inl ha
        · exact Or.inl hb
        · exact Or.inl hc
      · cases r
        · rcases edge with rfl | rfl | ⟨_,rfl⟩
          · exact Or.inr ⟨hat_inside port j.castSucc,True.intro⟩
          · exact Or.inl (hq j)
          · exact Or.inl hc
        · rcases edge with rfl | rfl | ⟨_,rfl⟩
          · exact Or.inr ⟨hat_inside port j.succ,True.intro⟩
          · exact Or.inl (hq j)
          · exact Or.inl ha
      · rcases edge with rfl | rfl | rfl
        · exact Or.inl ha.symm
        · exact Or.inl hb.symm
        · exact Or.inl hc.symm
      · exact Or.inr ⟨True.intro,True.intro⟩
      · exact Or.inr ⟨True.intro,True.intro⟩
      · cases l
        · rcases edge with rfl | rfl | ⟨_,rfl⟩
          · exact Or.inr ⟨True.intro,hat_inside port i.castSucc⟩
          · exact Or.inl (hq i).symm
          · exact Or.inl hc.symm
        · rcases edge with rfl | rfl | ⟨_,rfl⟩
          · exact Or.inr ⟨True.intro,hat_inside port i.succ⟩
          · exact Or.inl (hq i).symm
          · exact Or.inl ha.symm
      · exact Or.inr ⟨True.intro,True.intro⟩
      · exact Or.inr ⟨True.intro,True.intro⟩)

theorem sourceOfExterior_readback (E : H.Coloring Color) (hub : Color)
    (ha : E (port 0) ≠ hub) (hb : E (port 1) ≠ hub) (hc : E (port 2) ≠ hub)
    (hh : ∀ i, E (port (hats i)) = hub) (hq : ∀ i, E (port (frees i)) ≠ hub) (w : W) :
    exteriorColor port independent (sourceOfExterior port E hub ha hb hc hh hq) w = E w :=
  SingleClusterQuotient.colourValue_quotient (cluster port) hub (liftedField E hub)
    (lifted_constant port E hub hh) (.inl w)

variable [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
  (data : Data (Full (H := H) port))

/-- The literal smaller map supplies every initial colouring condition;
the final reconstruction retains the same complete repaired exterior. -/
theorem reconstruct (injective : Function.Injective port)
    (cyclic : data.IsVertexwiseCyclic) (connected : (Full (H := H) port).Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (turns : ∀ i j : Fin 7, i.val + 1 = j.val →
      data.toRotationSystem.phi ⟨(rim port i,.inr none),(hub_adjacent port i).symm⟩ =
        ⟨(.inr none,rim port j),hub_adjacent port j⟩)
    (edges : ∀ i : Fin 8, H.Adj (port i) (port (i+1)))
    (C : (source (H := H) port).Coloring Color) :
    ∃ D : H.Coloring Color, ∃ h : History (exteriorColor port independent C) D,
      h.length ≤ 6 ∧ Complete port D := by
  have outside (i : Fin 8) (not_hat : i ≠ 3 ∧ i ≠ 5 ∧ i ≠ 7) :
      .inl (port i) ∉ cluster port := by
    rw [port_inside_iff port injective]
    tauto
  apply FanSevenNativeRepair.repair port data injective cyclic connected planar turns edges
    (exteriorColor port independent C) (C none)
  · exact source_other port independent C 0 (outside 0 (by decide))
  · exact source_other port independent C 1 (outside 1 (by decide))
  · exact source_other port independent C 2 (outside 2 (by decide))
  · exact source_hat port independent C
  · intro i
    apply source_other port independent C (frees i)
    apply outside
    fin_cases i <;> decide

end
end FourColor.FanSevenQuotient
