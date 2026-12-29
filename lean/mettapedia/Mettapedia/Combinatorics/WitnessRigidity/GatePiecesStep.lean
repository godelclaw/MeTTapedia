import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverDAG

/-!
# Small regions supporting the steps of an acceptance certificate
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.GatePieces
open Finset DynamicCover
open scoped Classical

noncomputable section

variable {I H : Type*} {k s b : ℕ} {D : DAG I H k} {x : I → Bool}
variable {g h t : H} {L R : List (H × H)} {i : I}

/-- The most recent step of the record is at the head. -/
def foot (D : DAG I H k) : List (H × H) → Finset I
  | [] => ∅
  | (p,_) :: L => D.scope p ∪ foot D L

def region (D : DAG I H k) (q : H) (L : List (H × H)) :=
  D.scope q \ foot D L

def Ready (D : DAG I H k) (L : List (H × H)) (z : I → Bool) :=
  ∀ p ∈ L, D.yes p.1 z

/-- Agreement on the region for q, together with all earlier answers,
suffices to certify p. In particular q can witness an alternative for p. -/
def Pass (D : DAG I H k) (x : I → Bool) (L : List (H × H)) (p q : H) :=
  ∀ z, (∀ i ∈ region D q L, x i = z i) → Ready D L z → D.yes p z

def Steps (D : DAG I H k) (s : ℕ) (x : I → Bool) : List (H × H) → Prop
  | [] => True
  | (p,q) :: L => D.scope q ⊆ D.scope p ∧ (region D q L).card ≤ 2*s ∧
      Pass D x L p q ∧ Steps D s x L

theorem foot_append (D : DAG I H k) (L R : List (H × H)) :
    foot D (L ++ R) = foot D L ∪ foot D R := by
  induction L with
  | nil => simp [foot]
  | cons p L ih =>
    obtain ⟨p,q⟩ := p
    simp [foot,ih,union_assoc]

theorem region_sub : region D g L ⊆ D.scope g := sdiff_subset

theorem region_append (hd : Disjoint (D.scope g) (foot D R)) (L : List (H × H)) :
    region D g (L ++ R) = region D g L := by
  ext i
  simp only [region,mem_sdiff,foot_append,mem_union]
  exact ⟨fun h => ⟨h.1,fun e => h.2 (Or.inl e)⟩,
    fun h => ⟨h.1,fun e => e.elim h.2 (disjoint_left.mp hd h.1)⟩⟩

theorem Pass.append (hp : Pass D x L g h)
    (hd : Disjoint (D.scope h) (foot D R)) : Pass D x (L ++ R) g h := by
  intro z he hr
  rw [region_append hd] at he
  exact hp z he (fun p h => hr p (List.mem_append_left _ h))

theorem Steps.append (hl : Steps D s x L) (hr : Steps D s x R)
    (hd : Disjoint (foot D L) (foot D R)) : Steps D s x (L ++ R) := by
  induction L with
  | nil => exact hr
  | cons p L ih =>
    obtain ⟨p,q⟩ := p
    rw [foot,disjoint_union_left] at hd
    rw [Steps] at hl
    have hh := hd.1.mono_left hl.1
    rw [List.cons_append,Steps]
    exact ⟨hl.1,by rw [region_append hh];exact hl.2.1,hl.2.2.1.append hh,
      ih hl.2.2.2 hd.2⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.GatePieces
