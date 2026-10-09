import Mettapedia.GraphTheory.Kempe.HomProjection

/-! # Colouring reconstruction through vertex identifications

A graph homomorphism with a section and complete edge witnesses presents
an identification quotient. A colouring descends exactly when its values
agree on the fibres. Quotient Kempe histories pull back as histories of
actual components, reusing the physical homomorphism transport theorem.
One quotient switch may require several original component switches.
-/

namespace Mettapedia.GraphTheory.Kempe.Identification

open SimpleGraph Relation

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Exact quotient data retain all edges and a representative of each
identified class. Fibre colour agreement remains a joint condition. -/
structure QuotientData (G : SimpleGraph V) (H : SimpleGraph W) where
  project : G →g H
  representative : W → V
  right_inverse : Function.RightInverse representative project
  edge_witness : ∀ u v, H.Adj u v →
    ∃ x y, G.Adj x y ∧ project x = u ∧ project y = v

namespace QuotientData

variable (q : QuotientData G H)

def Compatible (C : G.Coloring α) : Prop :=
  ∀ u v, q.project u = q.project v → C u = C v

def descend (C : G.Coloring α) (compatible : q.Compatible C) : H.Coloring α :=
  .mk (fun w => C (q.representative w)) (by
    intro u v edge
    obtain ⟨x,y,xy,hx,hy⟩ := q.edge_witness u v edge
    have xu : C (q.representative u) = C x :=
      compatible _ _ ((q.right_inverse u).trans hx.symm)
    have yv : C (q.representative v) = C y :=
      compatible _ _ ((q.right_inverse v).trans hy.symm)
    rw [xu,yv]
    exact C.valid xy)

theorem descend_pullback (C : G.Coloring α) (compatible : q.Compatible C) :
    (q.descend C compatible).comp q.project = C := by
  ext v
  exact compatible _ _ (q.right_inverse (q.project v))

variable [Fintype V] [DecidableEq α]

/-- Connectivity in the quotient reconstructs a physical history between
the same original proper colouring witnesses. -/
theorem connected_fibre
    (connected : ∀ C D : H.Coloring α, D ∈ H.KempeClosure C)
    (C D : G.Coloring α) (hC : q.Compatible C) (hD : q.Compatible D) :
    D ∈ G.KempeClosure C := by
  have history : ReflTransGen (H.KempeStepAvoiding ∅)
      (q.descend C hC) (q.descend D hD) := by
    rw [kempeStepAvoiding_empty]
    exact connected _ _
  have pulled := kempe_path_comp q.project history
  rw [Set.preimage_empty, kempeStepAvoiding_empty,
    q.descend_pullback C hC, q.descend_pullback D hD] at pulled
  exact pulled

end QuotientData
end Mettapedia.GraphTheory.Kempe.Identification
