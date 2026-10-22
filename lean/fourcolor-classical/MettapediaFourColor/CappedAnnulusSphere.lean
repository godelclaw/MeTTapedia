import MettapediaFourColor.CappedAnnulusFaceTransport
import MettapediaFourColor.CappedAnnulusConnectivity
import MettapediaFourColor.TriangularRotationSphere

/-!
# Spherical assembly for independently certified caps

Local cap certificates, two symbolic annular triangles per column,
connectedness and the cap Euler budgets supply a genuine spherical
triangulation for every length and every pair of cap implementations.
-/

namespace FourColor.CappedAnnulus
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap
set_option backward.isDefEq.respectTransparency false

def ahead {n : ℕ} (i : Row n) (further : i.val < n) : Row n := ⟨i.val + 1,by omega⟩

theorem cancel_columns : ∀ c : Column, (c + 1) + 15 = c ∧ (c + 15) + 1 = c := by
  decide +kernel

def Turns (left right : CapData) (n : ℕ) (a b c : Vertex left right n) : Prop :=
  (rows left right n).next b a = c ∧ (rows left right n).next c b = a ∧
    (rows left right n).next a c = b

theorem turns_cubes (left right : CapData) (n : ℕ) (a b c : Vertex left right n)
    (turns : Turns left right n a b c) :
    facePair left right n (facePair left right n (facePair left right n (a,b))) = (a,b) ∧
    facePair left right n (facePair left right n (facePair left right n (b,c))) = (b,c) ∧
    facePair left right n (facePair left right n (facePair left right n (c,a))) = (c,a) := by
  rcases turns with ⟨first,second,third⟩
  simp [facePair,first,second,third]

theorem first_annular_triangle (left right : CapData) (n : ℕ) (i : Row n) (c : Column)
    (further : i.val < n) : Turns left right n
      (.inr (i,c)) (.inr (i,c + 1)) (.inr (ahead i further,c)) := by
  refine ⟨?_,?_,?_⟩
  · simpa [front,further,ahead,(cancel_columns c).1] using next_prev left right n i (c + 1)
  · simpa [back,ahead] using next_back_first left right n (ahead i further) c
  · simpa [front,further,ahead] using next_front_second left right n i c

theorem second_annular_triangle (left right : CapData) (n : ℕ) (i : Row n) (c : Column)
    (further : i.val < n) : Turns left right n
      (.inr (i,c)) (.inr (ahead i further,c)) (.inr (ahead i further,c + 15)) := by
  refine ⟨?_,?_,?_⟩
  · simpa [back,ahead] using next_back_second left right n (ahead i further) c
  · simpa [back,ahead,(cancel_columns c).2] using next_succ left right n (ahead i further) (c + 15)
  · simpa [front,further,ahead] using next_front_first left right n i c

theorem row_face_cube (left right : CapData) (n : ℕ) (i j : Row n) (c d : Column)
    (edge : rowAdj (i, c) (j, d)) :
    facePair left right n (facePair left right n (facePair left right n
      (.inr (i,c),.inr (j,d)))) = (.inr (i,c),.inr (j,d)) := by
  change (i = j ∧ (cycleGraph 16).Adj c d) ∨
    (i.val + 1 = j.val ∧ (c = d ∨ c = d + 1)) ∨
    (j.val + 1 = i.val ∧ (d = c ∨ d = c + 1)) at edge
  rcases edge with ⟨rfl,around⟩ | ⟨step,columns⟩ | ⟨step,columns⟩
  · rcases (cycle_columns c d).mp around with rfl | rfl
    · by_cases first : i.val = 0
      · have at_first : i = 0 := by
          apply Fin.ext
          simpa only [Fin.val_zero] using first
        subst i
        exact left_half_cube left right n (.inr c,.inr (c + 15)) rfl
      · let previous : Row n := ⟨i.val - 1,by have := i.isLt; omega⟩
        have further : previous.val < n := by dsimp [previous]; have := i.isLt; omega
        have reaches : ahead previous further = i := by apply Fin.ext; dsimp [ahead,previous]; omega
        have all := turns_cubes left right n _ _ _
          (second_annular_triangle left right n previous c further)
        simpa only [reaches] using all.2.1
    · by_cases last : i.val = n
      · have at_last : i = ⟨n,by omega⟩ := Fin.ext last
        rw [at_last]
        exact right_half_cube left right n (.inr c,.inr (c + 1)) rfl
      · have further : i.val < n := by have := i.isLt; omega
        exact (turns_cubes left right n _ _ _ (first_annular_triangle left right n i c further)).1
  · have further : i.val < n := by have := j.isLt; omega
    have reaches : ahead i further = j := Fin.ext step
    rcases columns with same | diagonal
    · subst d
      have all := turns_cubes left right n _ _ _ (second_annular_triangle left right n i c further)
      simpa only [reaches] using all.1
    · subst c
      have all := turns_cubes left right n _ _ _ (first_annular_triangle left right n i d further)
      simpa only [reaches] using all.2.1
  · have further : j.val < n := by have := i.isLt; omega
    have reaches : ahead j further = i := Fin.ext step
    rcases columns with same | diagonal
    · subst d
      have all := turns_cubes left right n _ _ _ (first_annular_triangle left right n j c further)
      simpa only [reaches] using all.2.2
    · subst d
      have all := turns_cubes left right n _ _ _
        (second_annular_triangle left right n j (c + 1) further)
      simpa only [reaches,(cancel_columns c).1] using all.2.2

theorem face_cube (left right : CapData) (n : ℕ) (u v : Vertex left right n)
    (edge : (graph left right n).Adj u v) :
    facePair left right n (facePair left right n (facePair left right n (u,v))) = (u,v) := by
  rcases u with (u | u) | ⟨i,c⟩
  all_goals rcases v with (v | v) | ⟨j,d⟩
  · exact left_half_cube left right n (.inl u,.inl v) edge
  · exact edge.elim
  · have at_first : j = 0 := by
      apply Fin.ext
      simpa only [endpoint,Fin.val_zero,Bool.false_eq_true,ite_false] using edge.1
    subst j
    exact left_half_cube left right n (.inl u,.inr d) edge.2
  · exact edge.elim
  · exact right_half_cube left right n (.inl u,.inl v) edge
  · have at_last : j = ⟨n,by omega⟩ := Fin.ext edge.1
    subst j
    exact right_half_cube left right n (.inl u,.inr d) edge.2
  · have at_first : i = 0 := by
      apply Fin.ext
      simpa only [endpoint,Fin.val_zero,Bool.false_eq_true,ite_false] using edge.1
    subst i
    exact left_half_cube left right n (.inr c,.inl v) edge.2
  · have at_last : i = ⟨n,by omega⟩ := Fin.ext edge.1
    subst i
    exact right_half_cube left right n (.inr c,.inl v) edge.2
  · exact row_face_cube left right n i j c d edge

def outer (left right : CapData) (n : ℕ) : (graph left right n).Dart :=
  ⟨(.inr (0,0),.inr (0,1)),Or.inl ⟨rfl,by
    change (cycleGraph 16).Adj (0 : Column) 1
    decide +kernel⟩⟩

def rotation (left right : CapData) (n : ℕ) := (rows left right n).rotation (outer left right n)

theorem cyclic (left right : CapData) (n : ℕ) : (rotation left right n).IsVertexwiseCyclic :=
  (rows left right n).cyclic (outer left right n)

theorem triangular (left right : CapData) (n : ℕ) : Triangular (rotation left right n) := by
  intro d
  apply Dart.ext
  change facePair left right n (facePair left right n (facePair left right n d.toProd)) = d.toProd
  exact face_cube left right n d.fst d.snd d.adj

theorem cap_length_balance (T : CapData) (side : Bool) :
    (∑ v : Cap T, (capTemplate T side v).length) + 6 = 6 * capSize T := T.lengthBalance side

theorem row_star_length (left right : CapData) (n : ℕ) (row : Row n × Column) :
    (star left right n (.inr row)).length = 6 := by
  rcases row with ⟨i,c⟩
  rfl

theorem dart_balance (left right : CapData) (n : ℕ) :
    Nat.card (graph left right n).Dart + 12 = 6 * Fintype.card (Vertex left right n) := by
  rw [(rows left right n).dart_count,vertex_count]
  simp only [rows,Fintype.sum_sum_type,star,List.length_map,annularStar,
    List.length_cons,List.length_nil,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Row,Column,
    nsmul_eq_mul,Nat.cast_id]
  have left_cap := cap_length_balance left false
  have right_cap := cap_length_balance right true
  omega

theorem sphere (left right : CapData) (n : ℕ) :
    SphericalSixStarSupply.Sphere (graph left right n) (rotation left right n) := by
  apply TriangularRotationSphere.of_dart_count (rotation left right n)
    (triangular left right n) (connected left right n) (cyclic left right n)
  simpa only [Nat.card_eq_fintype_card] using dart_balance left right n

end FourColor.CappedAnnulus
