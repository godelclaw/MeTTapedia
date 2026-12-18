import Mettapedia.QuantumTheory.YangMills.CenteredTileMoment

/-!
# Signed tile exchanges on open paths

Move one vertical step at a time across the horizontal run. The signed
difference between the two orders around a coarse square is a sum of
fine differences, each in its own two endpoint frames. The first tile of
a row will also be used from the square across the horizontal edge.
-/

set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.CenteredTileBound

open CenteredConnectors CenteredWords SU2CenteredBlock
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_mul quaternion_one norm_quaternion)
open WilsonPathDispersion (Letter Word)

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

namespace Exchange

def difference (a b c d : SU2) := quaternion (a*b) - quaternion (c*d)

def square (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) :=
  difference (CenteredWords.read e U x a) (CenteredWords.read e U (x+delta e a) b)
    (CenteredWords.read e U x b) (CenteredWords.read e U (x+delta e b) a)

theorem norm_square (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) :
    ‖square e U x a b‖ = curve e U x a b := by
  rw [← unit_rect,rect]
  simp only [run,lengthVec,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,mul_one]
  rfl

def line (e : Axis → X) (U : Field X SU2) (x : X) (a : Letter) (m : ℕ) :=
  run e U x (List.replicate m a)

@[simp] theorem zero (e : Axis → X) (U : Field X SU2) (x : X) (a : Letter) :
    line e U x a 0 = 1 := by simp [line,run]

theorem first (e : Axis → X) (U : Field X SU2) (x : X) (a : Letter) (m : ℕ) :
    line e U x a (m+1) =
      CenteredWords.read e U x a * line e U (x+delta e a) a m := by
  rw [line,List.replicate_succ,run]
  rfl

theorem last (e : Axis → X) (U : Field X SU2) (x : X) (a : Letter) (m : ℕ) :
    line e U x a (m+1) =
      line e U x a m * CenteredWords.read e U (x+m • delta e a) a := by
  induction m generalizing x with
  | zero => simp [first]
  | succ m ih =>
    rw [first,ih,first e U x, succ_nsmul,← add_assoc,add_right_comm x, mul_assoc]

/-- Position r of the vertical edge in a strip of width m. -/
def position (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) (m r : ℕ) :=
  quaternion (line e U x a r * CenteredWords.read e U (x+r • delta e a) b *
    line e U (x+r • delta e a+delta e b) a (m-r))

def unitMove (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) (m r : ℕ) :=
  position e U x a b m (r+1) - position e U x a b m r

theorem span (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter)
    {m r : ℕ} (hr : r < m) :
    unitMove e U x a b m r = quaternion (line e U x a r) *
      square e U (x+r • delta e a) a b *
      quaternion (line e U (x+r • delta e a+delta e b+delta e a) a (m-(r+1))) := by
  rw [unitMove,position,position,last,show m-r = m-(r+1)+1 by omega,first _ _ (_+delta _ _),
    succ_nsmul,← add_assoc,add_right_comm (x+r • delta e a) (delta e a) (delta e b)]
  simp only [square,difference,quaternion_mul,sub_mul,mul_sub,mul_assoc]

theorem sum_horizontal (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) (m : ℕ) :
    ∑ r ∈ range m, unitMove e U x a b m r =
      difference (line e U x a m) (CenteredWords.read e U (x+m • delta e a) b)
        (CenteredWords.read e U x b) (line e U (x+delta e b) a m) := by
  unfold unitMove
  rw [sum_range_sub]
  simp [position,difference]

def move (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) (m n s r : ℕ) :=
  quaternion (line e U x b s) * unitMove e U (x+s • delta e b) a b m r *
    quaternion (line e U (x+s • delta e b+delta e b+m • delta e a) b (n-(s+1)))

def row (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) (m n s : ℕ) :=
  quaternion (line e U x b s * line e U (x+s • delta e b) a m *
    line e U (x+s • delta e b+m • delta e a) b (n-s))

theorem step (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter)
    (m : ℕ) {n s : ℕ} (hs : s < n) :
    ∑ r ∈ range m, move e U x a b m n s r =
      row e U x a b m n s - row e U x a b m n (s+1) := by
  unfold move
  rw [← sum_mul,← mul_sum,sum_horizontal,row,row,last _ _ x b,
    show n-s = n-(s+1)+1 by omega,first _ _ (_+m • delta _ _),succ_nsmul,← add_assoc,
    add_right_comm (x+s • delta e b) (m • delta e a) (delta e b)]
  simp only [difference,quaternion_mul,sub_mul,mul_sub,mul_assoc]

theorem sum_rectangle (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) (m n : ℕ) :
    ∑ s ∈ range n, ∑ r ∈ range m, move e U x a b m n s r =
      difference (line e U x a m) (line e U (x+m • delta e a) b n)
        (line e U x b n) (line e U (x+n • delta e b) a m) := by
  refine Eq.trans (sum_congr rfl fun s hs => step e U x a b m (mem_range.mp hs)) ?_
  rw [sum_range_sub']
  simp [row,difference]

def across (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (a b : Letter)
    (p : Choice) :=
  difference (path e k U x a p) (path e k U (x+vector e k a) b p)
    (path e k U x b p) (path e k U (x+vector e k b) a p)

def sample (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (a b : Letter)
    (p : Choice) (s r : ℕ) :=
  quaternion (run e U x (connector p)) *
    move e U (x+lengthVec e (connector p)) a b (2*k+1) (2*k+1) s r *
    quaternion (run e U (x+vector e k a+vector e k b) (connector p))⁻¹

theorem samples (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (a b : Letter)
    (p : Choice) :
    ∑ s ∈ range (2*k+1), ∑ r ∈ range (2*k+1), sample e k U x a b p s r =
      across e k U x a b p := by
  simp only [sample,← sum_mul,← mul_sum,sum_rectangle,across,path,difference,
    add_right_comm x (vector e k b) (vector e k a),
    add_right_comm x (vector e k a) (lengthVec e (connector p)),
    add_right_comm x (vector e k b) (lengthVec e (connector p)),mul_assoc,inv_mul_cancel_left]
  simp only [quaternion_mul,sub_mul,mul_sub,mul_assoc,line,vector,cross]

def base (e : Axis → X) (x : X) (a b : Letter) (p : Choice) (s r : ℕ) :=
  x+lengthVec e (connector p)+s • delta e b+r • delta e a

theorem sample_norm (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (a b : Letter)
    (p : Choice) (s : ℕ) {r : ℕ} (hr : r < 2*k+1) :
    ‖sample e k U x a b p s r‖ = curve e U (base e x a b p s r) a b := by
  simp only [sample,move,span e U _ a b hr,norm_mul,norm_quaternion,norm_square,
    one_mul,mul_one,base]

def origin : Choice := (0,Equiv.refl _)
def offset (i : Axis) : Choice := (basis i,Equiv.refl _)

theorem origin_mem (k : ℕ) : origin ∈ paths k := by
  simp [origin,paths,mem_tile]

theorem offset_mem {k : ℕ} (hk : 1 ≤ k) (i : Axis) : offset i ∈ paths k := by
  refine mem_product.mpr ⟨mem_tile.mpr (fun j => ?_),mem_univ _⟩
  simp only [offset,basis,Pi.single_apply]
  split <;> omega

theorem origin_word : connector origin = [] := by decide
theorem offset_word (i : Axis) : connector (offset i) = [(i,false)] := by
  fin_cases i <;> decide

theorem base_shift (e : Axis → X) (x : X) (a : Letter) (i : Axis) (k : ℕ) :
    base e x a (i,false) (offset i) (2*k) 0 =
      base e (x+vector e k (i,false)) a (i,false) origin 0 0 := by
  simp only [base,origin_word,offset_word,lengthVec,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,add_zero,zero_smul,vector,add_smul,one_smul]
  abel

theorem shared (e : Axis → X) (U : Field X SU2) (x : X) (a : Letter) (i : Axis) (k : ℕ) :
    let b := (i,false)
    let y := x + vector e k b
    sample e k U x a b (offset i) (2*k) 0 * quaternion (line e U (y+vector e k a) b (2*k+1)) =
      quaternion (line e U x b (2*k+1)) * sample e k U y a b origin 0 0 := by
  let b := (i,false)
  let y := x + vector e k b
  have he : x+delta e b+(2*k) • delta e b = y := by
    unfold y vector
    rw [add_smul,one_smul,← add_assoc,add_right_comm x]
  have hw : x+vector e k a+vector e k b = y+vector e k a := add_right_comm _ _ _
  have hx : y+delta e b+(2*k+1) • delta e a = y+vector e k a+delta e b :=
    add_right_comm _ _ _
  change sample _ _ _ _ _ b _ _ _ * quaternion (line _ _ (y+vector e k a) b _) =
    quaternion (line _ _ x b _) * sample _ _ _ y _ b _ _ _
  simp only [sample,offset_word,origin_word,lengthVec,List.map_cons,List.sum_cons,
    List.map_nil,List.sum_nil,run,mul_one,one_mul,inv_one,quaternion_one,add_zero,move,
    zero_smul,zero,Nat.sub_self,Nat.add_sub_cancel]
  rw [first e U (y+vector e k a) b, first e U x b, hw,he,hx]
  simp only [b,quaternion_mul,mul_assoc]
  rw [← mul_assoc (quaternion (_)⁻¹),← quaternion_mul,inv_mul_cancel,quaternion_one,one_mul]

theorem swap_across (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (a b : Letter)
    (p : Choice) : across e k U x b a p = -across e k U x a b p := by
  simp only [across,difference,neg_sub]

theorem swap_square (e : Axis → X) (U : Field X SU2) (x : X) (a b : Letter) :
    square e U x b a = -square e U x a b := by
  simp only [square,difference,neg_sub]

/-- Mask by the fine bases even on a face outside the output region.
The same shared tile is then present on both sides or absent on both. -/
def kept (e : Axis → X) (k : ℕ) (U : Field X SU2) (P : Finset X)
    (x : X) (a b : Letter) (p : Choice) (s r : ℕ) :=
  if base e x a b p s r ∈ P then sample e k U x a b p s r else 0

def straight (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (b : Letter) :=
  quaternion (line e U x b (2*k+1))

@[simp] theorem norm_straight (e : Axis → X) (k : ℕ) (U : Field X SU2) (x : X) (b : Letter) :
    ‖straight e k U x b‖ = 1 := norm_quaternion _

theorem shared_kept (e : Axis → X) (U : Field X SU2) (P : Finset X)
    (x : X) (a : Letter) (i : Axis) (k : ℕ) :
    let b := (i,false)
    let y := x + vector e k b
    kept e k U P x a b (offset i) (2*k) 0 * straight e k U (y+vector e k a) b =
      straight e k U x b * kept e k U P y a b origin 0 0 := by
  dsimp only [kept]
  rw [base_shift]
  split
  · exact shared e U x a i k
  · simp

end Exchange
end Mettapedia.QuantumTheory.YangMills.CenteredTileBound
