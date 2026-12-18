import MettapediaFourColor.LocalBoundaryProfile
import MettapediaFourColor.LocalJointCost
import MettapediaFourColor.LocalReserve

/-!
# Composing joint switches with a running rank record

Different switches may require different optimal matchings at a common
sign field. A spare pair suffices to move between optima. The price of
each switch is charged to the current record, including the first time
the arriving witness improves that record.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor Relation
noncomputable section

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {p : V → F2}
  {a b : Actual G} {ok : Region V} {s r : ℕ}

private theorem neutral_from_record (walk : NeutralPath ok a b)
    (lo : r ≤ value a) (hi : value a ≤ r + 2 * s) :
    ReflTransGen (Paid ok s) (a,r) (b,min r (value b)) ∧ value b ≤ value a := by
  induction walk with
  | refl => rw [min_eq_left lo]; exact ⟨.refl,le_rfl⟩
  | @tail x y _ d ih =>
    have step : value y ≤ value x := d.2
    exact ⟨.tail ih.1 ⟨d.1,show min r (value y) = min (min r (value x)) (value y) by omega,
      show value y ≤ min r (value x) + 2 * s by have := ih.2; omega⟩,step.trans ih.2⟩

/-- A segment whose endpoints have the same record can be traversed
backwards. A record drop anywhere in the segment would prevent this. -/
private theorem reverse_flat {x y : HState G} (walk : ReflTransGen (Paid ok s) x y)
    (lo : x.2 ≤ value x.1) (hi : value x.1 ≤ x.2 + 2 * s) :
    y.2 ≤ x.2 ∧ y.2 ≤ value y.1 ∧
      (x.2 = y.2 → value y.1 ≤ y.2 + 2 * s ∧ ReflTransGen (Paid ok s) y x) := by
  induction walk with
  | refl => exact ⟨le_rfl,lo,fun _ => ⟨hi,.refl⟩⟩
  | @tail u v _ d ih =>
    obtain ⟨⟨E,k,e⟩,rec,cap⟩ := d
    obtain ⟨dec,low,rev⟩ := ih
    refine ⟨by omega,by omega,fun eq => ?_⟩
    obtain ⟨bound,back⟩ := rev (by omega)
    exact ⟨by omega,.head ⟨⟨E,k,fun i j h => e i j (Or.symm h)⟩,by omega,by omega⟩ back⟩

variable (allow : ∀ E, Touching G E → ok E) (spare : 1 ≤ s)

include allow spare in
private theorem reoptimize (h : State G M p) (lo : r ≤ rank M)
    (hi : rank M ≤ r + 2 * s) (floor : deficit G p ≤ r) :
    ReflTransGen (Paid ok s) (now h,r) (now (best_legal (good h)),deficit G p) := by
  obtain ⟨N,t,d,w⟩ := optimize h
  have join := optimal_route t (best_legal (good h)) rfl
    (show rank N ≤ deficit G p + 2 by omega)
  change ReflTransGen _ (now t,deficit G p) _ at join
  have go : NeutralPath ok (now h) (now t) := by
    refine ReflTransGen.mono ?_ _ _ w
    rintro a b ⟨⟨E,k,e⟩,z⟩
    exact ⟨⟨E,allow E k,e⟩,z⟩
  have start := (neutral_from_record (s := s) go lo hi).1
  rw [show value (now t) = deficit G p from d,min_eq_right floor] at start
  refine start.trans (ReflTransGen.mono ?_ _ _ join)
  rintro a b ⟨⟨E,k,e⟩,z,v⟩
  exact ⟨⟨E,allow E k,e⟩,z,by omega⟩

/-- Each field is visited at an optimum. Loss on arrival can exceed the
spare allowance when the new optimum improves enough to pay for it. -/
def Switch (ok : Region V) (s : ℕ) (u v : Field G) : Prop :=
  Fits ok (Clash (req G u.val) (req G v.val)) ∧
  deficit G v.val ≤ deficit G u.val ∧
  switchRank G u.val v.val ≤ deficit G u.val + 2 * s ∧
  switchRank G v.val u.val ≤ deficit G u.val + 2 * s

theorem Switch.of_loss {u v : Field G}
    (region : Fits ok (Clash (req G u.val) (req G v.val)))
    (drop : deficit G v.val ≤ deficit G u.val) (left : loss G u.val v.val ≤ s)
    (right : deficit G v.val + 2 * loss G v.val u.val ≤ deficit G u.val + 2 * s) :
    Switch ok s u v := by
  obtain ⟨_,_,_,_,_,ha,hb,l,r⟩ := joint_switch u.property v.property
  exact ⟨region,drop,by omega,by omega⟩

def checkpoint (u : Field G) : HState G :=
  (now (best_legal u.property),deficit G u.val)

/-- The editable region may contain additional edges. Both interior
budgets use the same maximizing witness for the selected port pattern. -/
def Regional (ok : Region V) (s : ℕ) (u v : Field G) : Prop :=
  deficit G v.val ≤ deficit G u.val ∧
  ∃ H, H ≤ G ∧ Fits ok H.Adj ∧
    ∃ U ∈ (Exterior.ports G H).powerset,
      let W := Exterior.representative G H u.val v.val U
      Exterior.Admits G H W u.val ∧ Exterior.Admits G H W v.val ∧
      Exterior.cost G H W u.val ≤ deficit G u.val + 2 * s ∧
      Exterior.cost G H W v.val ≤ deficit G u.val + 2 * s

theorem regional_iff {u v : Field G} :
    Regional ok s u v ↔ deficit G v.val ≤ deficit G u.val ∧
      ∃ M N, State G M u.val ∧ State G N v.val ∧ Fits ok (Change M N) ∧
        rank M ≤ deficit G u.val + 2 * s ∧ rank N ≤ deficit G u.val + 2 * s := by
  constructor
  · rintro ⟨le,H,h,⟨E,k,e⟩,w⟩
    obtain ⟨M,N,a,b,eq,l,r⟩ := (Exterior.profile_iff h _ _).mpr w
    refine ⟨le,M,N,a,b,⟨E,k,fun i j d => e i j ?_⟩,l,r⟩
    by_contra n
    have same := congrArg (fun A : SimpleGraph V => A.Adj i j) eq
    change (M.Adj i j ∧ ¬H.Adj i j) = (N.Adj i j ∧ ¬H.Adj i j) at same
    exact d.elim (fun t => t.2 ((show N.Adj i j ∧ ¬H.Adj i j from same ▸ ⟨t.1,n⟩).1))
      (fun t => t.2 ((show M.Adj i j ∧ ¬H.Adj i j from same.symm ▸ ⟨t.1,n⟩).1))
  rintro ⟨le,M,N,a,b,f,l,r⟩
  let H := (M \ N) ⊔ (N \ M)
  have h : H ≤ G := sup_le (sdiff_le.trans a.sub) (sdiff_le.trans b.sub)
  refine ⟨le,H,h,f,(Exterior.profile_iff h _ _).mp ⟨M,N,a,b,?_,l,r⟩⟩
  ext i j
  simp only [H,sup_adj,sdiff_adj]
  tauto

theorem Switch.regional {u v : Field G} (step : Switch ok s u v) : Regional ok s u v := by
  obtain ⟨⟨E,k,e⟩,drop,left,right⟩ := step
  obtain ⟨A,B,a,b,edits,cap,cost⟩ :=
    (switch_rank_iff u.property v.property _ _).mpr ⟨left,right⟩
  exact regional_iff.mpr ⟨drop,A,B,a,b,⟨E,k,fun i j h => e i j ((edits i j).mp h)⟩,cap,cost⟩

include allow spare in
theorem Regional.realize {u v : Field G} (step : Regional ok s u v) :
    ReflTransGen (Paid ok s) (checkpoint u) (checkpoint v) := by
  obtain ⟨drop,A,B,a,b,edits,cap,cost⟩ := regional_iff.mp step
  have pre := reoptimize allow spare a (minimum a) cap le_rfl
  have out := (reverse_flat pre (minimum a) cap).2.2 rfl
  have post := reoptimize allow spare b (min_le_right (deficit G u.val) (rank B))
    (by omega) (le_min drop (minimum b))
  have cross : Paid ok s (now a,deficit G u.val) (now b,min (deficit G u.val) (rank B)) :=
    ⟨edits,rfl,cost⟩
  exact out.2.trans (.head cross post)

include allow spare in
theorem regional_path {u v : Field G} (walk : ReflTransGen (Regional ok s) u v) :
    ReflTransGen (Paid ok s) (checkpoint u) (checkpoint v) := by
  induction walk with
  | refl => exact .refl
  | tail _ step ih => exact ih.trans (step.realize allow spare)

include allow spare in
theorem regional_finish {v : Field G} (start : Actual G)
    (route : ReflTransGen (Regional ok s) (view start) v) (zero : deficit G v.val = 0) :
    ∃ b, Buffered ok s start b ∧ value b = 0 := by
  have pre := reoptimize allow spare start.property le_rfl
    (Nat.le_add_right _ _) (minimum start.property)
  exact ⟨_,⟨_,pre.trans (regional_path allow spare route)⟩,zero⟩

include allow spare in
theorem buffered_finish {v : Field G} (start : Actual G)
    (route : ReflTransGen (Switch ok s) (view start) v) (zero : deficit G v.val = 0) :
    ∃ b, Buffered ok s start b ∧ value b = 0 :=
  regional_finish allow spare start
    (ReflTransGen.mono (fun _ _ h => Switch.regional h) _ _ route) zero

/-- At deficiency two a strict accounting gain pays for the entire
remaining deficit. A single joint switch, with arbitrary preparation
and cleanup, suffices if its two boundary ranks fit the record. -/
theorem one_pair_finish [DecidableEq V] (start : Actual G) (v : Field G)
    (two : deficit G (view start).val = 2)
    (gain : released G (view start).val v.val + loss G (view start).val v.val <
      released G v.val (view start).val + loss G v.val (view start).val)
    (left : switchRank G (view start).val v.val ≤ 4)
    (right : switchRank G v.val (view start).val ≤ 4) :
    ∃ b, Buffered (Width (max 2
      (clashEdges (req G (view start).val) (req G v.val)).card)) 1 start b ∧ value b = 0 := by
  classical
  have eq := accounting (view start).property v.property
  have zero : deficit G v.val = 0 := by omega
  refine buffered_finish (fun E e => le_trans e.1 (le_max_left _ _)) le_rfl start
    (.single ⟨?_,by omega,by omega,by omega⟩) zero
  refine ⟨_,le_max_right _ _,fun i j c => Finset.mem_filter.mpr ⟨?_,i,j,rfl,c⟩⟩
  exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

end
end FourColor.Augment.Local
