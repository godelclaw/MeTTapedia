import MettapediaFourColor.FiveRingCodes

/-!
# Replayable local counterexample searches

The opposition edge at column zero tests one arbitrary position. Rotating
all rows together brings any violating column there. The colour omitted
by the two outside rings is named 3.
-/
namespace FourColor.FiveRingCodes
open FiveCylinder FiveBandPalette FiveRingReturn

def clash : Bans := band 0 1 ++ omitD 0 ++ omitD 1
def drift : Bans := band 0 1 ++ band 1 2 ++ omitD 0 ++ omitD 2 ++ edge (2,0) (0,1)
def fork : Bans := band 0 1 ++ band 0 2 ++ omitD 0 ++ rare 1 ++ rare 2 ++ edge (1,0) (2,0)
def noRun : Bans := each fun i : Column => each fun x : Colour => each fun y : Colour =>
  [[((0,i),x),((0,i+1),y),((0,i+1+1),x),((0,i+1+1+1),y)]]
def noFrame : Bans := ring 0 ++ omitD 0 ++ noRun

theorem clash_iff (F : Field) : legal F clash ↔
    joins (atRow F 0) (atRow F 1) ∧ cap 3 (atRow F 0) ∧ cap 3 (atRow F 1) := by
  simp only [clash,both,missing,adjacent,and_assoc]

theorem drift_iff (F : Field) : legal F drift ↔
    joins (atRow F 0) (atRow F 1) ∧ joins (atRow F 1) (atRow F 2) ∧
    cap 3 (atRow F 0) ∧ cap 3 (atRow F 2) ∧ atRow F 2 0 ≠ atRow F 0 1 := by
  simp only [drift,both,missing,adjacent,diff,atRow,and_assoc]

theorem fork_iff (F : Field) : legal F fork ↔
    joins (atRow F 0) (atRow F 1) ∧ joins (atRow F 0) (atRow F 2) ∧
    cap 3 (atRow F 0) ∧ Sparse 3 (atRow F 1) ∧ Sparse 3 (atRow F 2) ∧
    atRow F 1 0 ≠ atRow F 2 0 := by
  simp only [fork,both,missing,adjacent,diff,once,atRow,and_assoc]

theorem frame_iff (F : Field) : legal F noFrame ↔
    rim (atRow F 0) ∧ cap 3 (atRow F 0) ∧
    ¬ ∃ i, atRow F 0 i = atRow F 0 (i+1+1) ∧ atRow F 0 (i+1) = atRow F 0 (i+1+1+1) := by
  simp only [noFrame,both,around,missing,and_assoc,noRun,allIndices,single,reject_cons,
    reject_nil,or_false,atRow]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h ⟨i,l,r⟩
    exact (h i _ _).elim (fun ne => ne rfl) (fun u =>
      u.elim (fun ne => ne rfl) (fun v => v.elim (fun ne => ne l.symm) (fun ne => ne r.symm)))
  · intro h i x y
    by_contra! e
    exact h ⟨i,e.1.trans e.2.2.1.symm,e.2.1.trans e.2.2.2.symm⟩

def Refuted (q : Bans) : Prop := ¬ ∃ t, models t (constraints q)

theorem refute_clash : Refuted clash := by
  rw [Refuted,exact_encoding]
  rintro ⟨F,h⟩
  obtain ⟨ab,p,q⟩ := (clash_iff F).mp h
  have zero {a} (da : cap 3 a) : cost a = 0 := by
    have off (i) := (da i).symm
    simp [cost,unitCost,off]
  have low := band_cost ab
  rw [zero p,zero q] at low
  omega

theorem refute_drift : Refuted drift := by
  rw [Refuted,exact_encoding]
  rintro ⟨F,h⟩
  obtain ⟨ab,bc,p,q,ne⟩ := (drift_iff F).mp h
  exact ne (congrFun (forced ab bc p q) 0)

theorem refute_fork : Refuted fork := by
  rw [Refuted,exact_encoding]
  rintro ⟨F,h⟩
  obtain ⟨ab,ac,p,b,c,ne⟩ := (fork_iff F).mp h
  exact ne (congrFun ((relay ab.1 p).unique ⟨ab,b⟩ ⟨ac,c⟩) 0)

theorem refute_frame : Refuted noFrame := by
  rw [Refuted,exact_encoding]
  rintro ⟨F,h⟩
  obtain ⟨a,p,ne⟩ := (frame_iff F).mp h
  exact ne (alternating_run a p)

end FourColor.FiveRingCodes
