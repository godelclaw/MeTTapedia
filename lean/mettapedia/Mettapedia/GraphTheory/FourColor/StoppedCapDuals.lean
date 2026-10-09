import Mettapedia.GraphTheory.FourColor.StoppedCapDualData

/-! # Exact cap readings and universal face recolouring

The verified geometric charts interpret all original incidences, including
ports. Low-degree lifting connects every pair of proper cap colourings.
Physical repair and full ring reconstruction are separate consumers.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedCapDuals

open Mettapedia.GraphTheory.Kempe.OrderedElimination
open CubicRotationByteCertificate GoertzelV24FaceOrbitIncidence
open StoppedRowResidualGeometry StoppedRowCommandConsumers.Residual228

/-- Every charted adjacency is witnessed by an actual retained source edge,
and every such incidence appears. Exposed ports are included. -/
theorem edge_reading (s : Fin 2) (u v : Fin 58) :
    (graph s).Adj u v ↔ ∃ d : Source.RS.D, inside s d.1 ∧
      ((Source.faceLabel d = face s u ∧ Source.faceLabel (Source.RS.alpha d) = face s v) ∨
       (Source.faceLabel d = face s v ∧ Source.faceLabel (Source.RS.alpha d) = face s u)) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h.2
    rcases hj with hj | hj
    · have he : Fin.ofNat 58 (upper s u j) = v := by
        apply Fin.ext
        simp [hj]
      obtain ⟨hi, hw⟩ := witnesses_checked s u j (hj ▸ v.isLt)
      exact ⟨witness s u j, hi, by simpa only [he] using hw⟩
    · have he : Fin.ofNat 58 (upper s v j) = u := by
        apply Fin.ext
        simp [hj]
      obtain ⟨hi, hw⟩ := witnesses_checked s v j (hj ▸ u.isLt)
      exact ⟨witness s v j, hi, by simpa only [he, or_comm] using hw⟩
  · rintro ⟨d, hd, h⟩
    have ha := (edges_checked s d hd).2.2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa only [h1, h2, face_index_checked.1] using ha
    · have hb : (graph s).Adj v u := by
        simpa only [h1, h2, face_index_checked.1] using ha
      exact hb.symm

theorem orbit_face_eq_iff (d : Source.RS.D) (f : Fin 116) :
    dartOrbitFace Source.RS d = Source.reading.faces.symm f ↔ Source.faceLabel d = f := by
  have h : Source.reading.faces (dartOrbitFace Source.RS d) = Source.faceLabel d := rfl
  constructor
  · intro he
    rw [← h, he, Equiv.apply_symm_apply]
  · intro he
    apply Source.reading.faces.injective
    rw [h, he, Equiv.apply_symm_apply]

/-- The graph is a literal subgraph of the original quotient facial dual,
with its original cut incidences, rather than an inferred abstract shape. -/
theorem literal_edge_reading (s : Fin 2) (u v : Fin 58) :
    (graph s).Adj u v ↔ ∃ d : Source.RS.D, inside s d.1 ∧
      ((dartOrbitFace Source.RS d = Source.reading.faces.symm (face s u) ∧
        dartOrbitFace Source.RS (Source.RS.alpha d) = Source.reading.faces.symm (face s v)) ∨
       (dartOrbitFace Source.RS d = Source.reading.faces.symm (face s v) ∧
        dartOrbitFace Source.RS (Source.RS.alpha d) = Source.reading.faces.symm (face s u))) := by
  simp only [orbit_face_eq_iff]
  exact edge_reading s u v

/-- Every pair of proper four-colour witnesses on either actual cap has a
finite history of ordinary component switches. No successful history is supplied. -/
theorem kempe_connected (s : Fin 2) (C D : (graph s).Coloring Color) :
    D ∈ (graph s).KempeClosure C :=
  forward_connected (upper s) (higher_checked s) (by decide +kernel) C D

end Mettapedia.GraphTheory.FourColor.StoppedCapDuals
