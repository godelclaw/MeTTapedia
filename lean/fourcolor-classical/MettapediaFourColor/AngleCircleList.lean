import MettapediaFourColor.AngleCircleRun

/-!
# Generating ring labels from the first pruning
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

def firstRing (D : Book) : Ring := ⟨D,next,links rootMoves D⟩

def stacker : Readout ℕ := ⟨0,fun _ b tail => b + radix * tail⟩

def origins (D : Book) (a : ℕ) :=
  (rings (firstRing D) stacker a (size a)).map (fun n => a + radix * n)

def rotateLabels (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => a :: rotateLabels (ahead a) n

def group (D : Book) (n p : ℕ) :=
  (origins D (n+5+16*p)).flatMap fun a => rotateLabels a (n+5)

def region (D : Book) (n : ℕ) := (roots n).flatMap (group D n)

def allLabels (D : Book) := (List.range 6).flatMap (region D)

variable {D : Book} {x : Halo}
  (ok : certified rootMoves D 9 starts)

def station (x : Halo) (i : ℤ) := encode ((turnWord ^ i) x.1)
def neighbour (x : Halo) (i : ℤ) := encode (x.2 i)

include ok in
theorem Good.formed (h : Good x) :
    Formed (firstRing D) (station x) (neighbour x) x.1.1 := by
  refine ⟨fun i => keep_pair ok (h.1 i).1,?_,?_,?_⟩
  · intro i
    change next (encode _) = encode _
    rw [next_code (regular (centre h i)),add_comm i,zpow_add,zpow_one,Equiv.Perm.mul_apply]
  · intro i
    change (kept D (prev (encode (x.2 i)))).contains (next (encode (x.2 (i+1)))) = true
    rw [prev_code (here h i),next_code (here h (i+1)),List.contains_iff_mem]
    exact keep_pair ok (h.1 i).2
  · have a : x.2 (x.1.1:ℤ) = x.2 0 := by
      simpa only [zero_add] using (show x.2 (0+(x.1.1:ℤ)) = x.2 0 from h.2 0)
    exact congrArg encode a

theorem follows (x : Halo) (j : ℤ) (n : ℕ) :
    follow stacker (station x) (neighbour x) j n = stack (fun i => x.2 (i+j)) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [follow,ih,stack,zero_add]
    simp only [stacker,neighbour,add_assoc,add_comm j 1]

include ok in
theorem origin (h : Good x) : mark x ∈ origins D (encode x.1) := by
  have sm := regular (centre h).here
  have p := (h.formed ok).complete stacker (by have := sm.lower;omega)
  rw [follows] at p
  simp only [station,zpow_zero,Equiv.Perm.one_apply,add_zero] at p
  rw [origins,size_code sm]
  exact List.mem_map.mpr ⟨_,p,rfl⟩

theorem mem_rotateLabels (h : Good x) {i n : ℕ} (a : i < n) :
    mark (offset x i) ∈ rotateLabels (mark x) n := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    rw [rotateLabels]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.cast_succ,← offset_apply,offset_one,ahead_mark h]
      have g := h.move 1
      rw [offset_one] at g
      exact List.mem_cons_of_mem _ (ih g (by omega))

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
