import MettapediaFourColor.StripCapEdgeRelease
import MettapediaFourColor.PatchBoundaryGluing

/-! # Whole-map reconstruction after geometric cap-edge release

An exact source reading with complete core stars reconstructs the whole
ambient graph after the one-switch exterior repair. The induced exterior
has strictly fewer vertices. The shell, local degrees and initial boundary
remain explicit; neither automatic input supply nor coverage is asserted.
-/

namespace FourColor.StripCapEdgeReconstruction

open SimpleGraph Color TriangleStripAnchors StripResponseSummary
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

theorem whole_repair {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (f : input0099.graph →g G)
    (injective : Set.InjOn f {i : Fin 19 | 11 ≤ i.val})
    (no_capture : ∀ i : Fin 19, i.val < 11 → f i ∉ f '' {j : Fin 19 | 11 ≤ j.val})
    (e : H ↪g G)
    (outside : ∀ w, e w ∉ f '' {i : Fin 19 | 11 ≤ i.val})
    (covers : ∀ v, v ∉ f '' {i : Fin 19 | 11 ≤ i.val} → ∃ w, e w = v)
    (stars : ∀ i : Fin 19, 11 ≤ i.val → ∀ v, G.Adj (f i) v →
      ∃ j, input0099.graph.Adj i j ∧ f j = v)
    (ports : Fin 11 → W) (boundary : ∀ i, e (ports i) = f (port i))
    (ports_injective : Function.Injective ports)
    (shell : StripCapEdgeRelease.Shell (G := H) ports)
    (u : W) (u0 : H.Adj u (ports 0)) (u1 : H.Adj u (ports 1))
    (u2 : H.Adj u (ports 2)) (distinct : u ≠ ports 10)
    (corner : H.Adj (ports 0) (shell.point 9))
    (corner_ten : H.Adj (shell.point 9) (ports 10))
    (degree0 : H.degree (ports 0) ≤ 4) (degree1 : H.degree (ports 1) ≤ 3)
    (l : Fin 3) (C : H.Coloring Color)
    (initial : ∀ i, C (ports i) = StripCapEdgeRelease.boundary l i) :
    Fintype.card W < Fintype.card V ∧
      ∃ D : H.Coloring Color, ∃ h : History C D, h.length = 1 ∧
        ∃ K : G.Coloring Color, ∀ w, K (e w) = D w := by
  classical
  have embedding : ∀ i j, input0099.graph.Adj (port i) (port j) →
      H.Adj (ports i) (ports j) := by
    intro i j edge
    apply e.map_adj_iff.mp
    rw [boundary,boundary]
    exact f.map_adj edge
  obtain ⟨D,h,length,k,agree⟩ := StripCapEdgeRelease.repair l C ports
    ports_injective embedding shell initial u u0 u1 u2 distinct corner corner_ten degree0 degree1
  let interior : Set (Fin 19) := {i | 11 ≤ i.val}
  let assignment (v : V) : Color :=
    if hv : v ∉ f '' interior then D (covers v hv).choose else c0
  have read (w : W) : assignment (e w) = D w := by
    dsimp only [assignment]
    rw [dite_eq_left (outside w)]
    exact congrArg D (e.injective (covers _ (outside w)).choose_spec)
  have valid {v w} (hv : v ∉ f '' interior) (hw : w ∉ f '' interior)
      (edge : G.Adj v w) : assignment v ≠ assignment w := by
    obtain ⟨a,rfl⟩ := covers v hv
    obtain ⟨b,rfl⟩ := covers w hw
    rw [read,read]
    exact D.valid (e.map_adj_iff.mp edge)
  have agreement (a) (ha : a ∉ interior) : k a = assignment (f a) := by
    have bound : a.val < 11 := by change ¬11 ≤ a.val at ha; omega
    let i : Fin 11 := ⟨a.val,bound⟩
    have same : port i = a := Fin.ext rfl
    rw [← same,← boundary,read]
    exact agree i
  obtain ⟨K,_,hK⟩ := PatchBoundaryGluing.reconstruct f interior injective
    (fun i hi => no_capture i (by change ¬11 ≤ i.val at hi; omega))
    stars k assignment valid agreement
  refine ⟨?_,D,h,length,K,fun w => (hK _ (outside w)).trans (read w)⟩
  apply Fintype.card_lt_of_injective_of_notMem e e.injective (b := f 11)
  rintro ⟨w,hw⟩
  exact outside w ⟨11,by decide,hw.symm⟩

end FourColor.StripCapEdgeReconstruction
