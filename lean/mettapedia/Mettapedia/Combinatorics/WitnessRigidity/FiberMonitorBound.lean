import Mettapedia.Combinatorics.WitnessRigidity.FiberMonitorProduct

/-!
# A sum of cut widths bounds the product cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
open Finset CrossRead SkipProgram ResidualMemory
open scoped Classical

noncomputable section


universe v

variable {I : Type v} {Q : Type*} {M : Machine I Q} {q : Q} {x y z : Bits I}
variable {t u b : ℕ} {i j : I} {d : Bool} {f g : Test I} {S : Set (Test I)}
variable {U V : Finset I}

variable [Fintype I] {A T : Finset (Node I)}

def expense (g : Test I) (T : Finset (Node I)) :=
  ∑ a ∈ T, (menu g a.2).card

theorem Diagram.cost (hd : Diagram T f) (op : Prop → Prop → Prop) (g : Test I) :
    ∃ (Q : Type v) (_ : Fintype Q) (P : Machine I Q), Free P ∧
      Wins P = liftOp op f g ∧ Fintype.card Q ≤ expense g T := by
  obtain ⟨P,_,hp,he⟩ := (hd.closed op g).free (FiberMonitor.root hd op g)
  refine ⟨_,inferInstance,P,hp,he,?_⟩
  rw [← Set.toFinset_card,show (↑(productSet op T g) : Set (Test I)).toFinset =
    productSet op T g by ext; simp]
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem monitor (hs : Closed S) (hf : f ∈ S) (hg : Width g b) (op : Prop → Prop → Prop) :
    ∃ (Q : Type v) (_ : Fintype Q) (P : Machine I Q), Free P ∧
      Wins P = liftOp op f g ∧
      Fintype.card Q ≤ volume (Fintype.card I) (Fintype.card S)*b := by
  obtain ⟨T,hd,ht⟩ := assemble hs hf
  obtain ⟨Q,fin,P,hp,he,hc⟩ := hd.cost op g
  refine ⟨Q,fin,P,hp,he,hc.trans ?_⟩
  calc
    expense g T ≤ ∑ _ ∈ T, b := sum_le_sum fun _ _ => hg _
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ ht

theorem product (M : Machine I Q) (hg : Width g b) (op : Prop → Prop → Prop) :
    ∃ (Q' : Type v) (_ : Fintype Q') (P : Machine I Q'), Free P ∧
      Wins P = liftOp op (Wins M) g ∧
      Fintype.card Q' ≤ volume (Fintype.card I) (Fintype.card (bank M))*b :=
  monitor (closed M) (root_mem M) hg op

theorem free_product [Fintype Q] (hm : Free M) (hg : Width g b) (op : Prop → Prop → Prop) :
    ∃ (Q' : Type v) (_ : Fintype Q') (P : Machine I Q'), Free P ∧
      Wins P = liftOp op (Wins M) g ∧
      Fintype.card Q' ≤ volume (Fintype.card I) (Fintype.card Q)*b := by
  obtain ⟨Q',fin,P,hp,he,hc⟩ := product M hg op
  refine ⟨Q',fin,P,hp,he,hc.trans (Nat.mul_le_mul_right _ ?_)⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hm.count) _
end

end Mettapedia.Combinatorics.WitnessRigidity.FiberMonitor
