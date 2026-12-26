import Mettapedia.QuantumTheory.YangMills.CenteredExterior

/-!
# Ordered paths through a single centered vertex

A link field supported on the edges of a star has eight outward
values, with no commutation hypothesis. For crossings from that
center, a translated straight segment can return to the center
only on the opposite axis. Its first passage cancels the value
of the outgoing connector in group order.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths

open CenteredConnectors CenteredWords Exterior WilsonCenteredPaths
open WilsonPathDispersion (Letter Word back)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open CenteredTileBound (point point_inj)

variable {E : Type*} [Group E] {n : Axis → ℕ} {k : ℕ}

def sign (a : Letter) : ℤ := if a.2 then -1 else 1

theorem sign_cases (a : Letter) : sign a = 1 ∨ sign a = -1 := by
  unfold sign
  split <;> simp

theorem step_eq (a : Letter) : delta basis a = step a.1 (sign a) := by
  funext i
  rcases a with ⟨j,_|_⟩ <;> by_cases he : i = j <;>
    simp [step,delta,basis,sign,he]

theorem back_step (a : Letter) : step a.1 (-sign a) = delta basis (back a) := by
  rw [step_eq]
  rcases a with ⟨j,_|_⟩ <;> simp [back,sign]

def slot (a : Letter) : Fin 8 := ⟨a.1.val + if a.2 then 4 else 0, by
  split <;> omega⟩

theorem slot_eq (a : Letter) : direction (slot a) = delta basis a := by
  rw [step_eq]
  rcases a with ⟨i,_|_⟩ <;> fin_cases i <;> decide

private lemma has_last {u : Word} (h : u ≠ []) : ∃ v a, u = v ++ [a] := by
  induction u using List.reverseRecOn with
  | nil => contradiction
  | append_singleton v a _ => exact ⟨v,a,rfl⟩

private lemma prefix_ne {p : Choice} {u v : Word} (he : connector p = u ++ v)
    (hu : u ≠ []) : lengthVec basis u ≠ 0 := by
  obtain ⟨w,a,rfl⟩ := has_last hu
  have ha : a ∈ connector p := by simp [he]
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  have hs : a.2 = decide (p.1 a.1 < 0) := (List.mem_replicate.mp hi).2.symm ▸ rfl
  rw [List.append_assoc] at he
  have hv := (prefix_visits p w _ he a.1).1
  intro hh
  have hx : lengthVec basis w a.1 + (if a.2 then -1 else 1) = 0 := by
    have := congrFun hh a.1
    change lengthVec basis (w ++ [a]) a.1 = 0 at this
    simp only [lengthVec,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Pi.add_apply,step_eq,step,ite_true] at this
    exact this
  rw [hs] at hx
  split at hx <;> simp_all only [decide_eq_true_eq] <;> omega

private theorem prefix_tile {p : Choice} (hp : p ∈ paths k)
    {u v : Word} (he : connector p = u ++ v) : lengthVec basis u ∈ tile k := by
  apply mem_tile.mpr
  intro i
  have := (prefix_visits p u v he i).1
  have := mem_tile.mp (mem_product.mp hp).1 i
  omega

theorem run_one {X : Type*} [AddCommGroup X] (e : Axis → X) (x : X) (w : Word) :
    run e (1 : Field X E) x w = 1 := by
  induction w generalizing x with
  | nil => rfl
  | cons a t ih => simp [run,CenteredWords.read,ih]

theorem anchor_zero (k : ℕ) (n : Axis → ℕ) : anchor k n 0 = 0 := by
  funext i
  simp [anchor]

variable [∀ i, NeZero (n i)]

private lemma prefix_zero {p : Choice} (hp : p ∈ paths k)
    {u v : Word} (he : connector p = u ++ v) (hu : u ≠ []) :
    lengthVec (unit (dilate k n)) u ≠ 0 := by
  intro hz
  have hm : (0 : Site) ∈ tile k := mem_tile.mpr (by simp)
  have heq : point k n 0 (lengthVec basis u) = point k n 0 0 := by
    funext j
    have hh := congrFun hz j
    rw [length_cast] at hh
    simp [point,hh]
  have hx := point_inj (n := n) k
    (a₁ := (0,⟨_,prefix_tile hp he⟩)) (a₂ := (0,⟨_,hm⟩)) heq
  exact prefix_ne he hu (congrArg (fun t : Box n × ↥(tile k) => t.2.val) hx)

variable {U : Field (Box (dilate k n)) E} {p : Choice}

theorem connector_head (h : Agree {0} U 1) (hp : p ∈ paths k)
    {a : Letter} {w : Word} (he : connector p = a :: w) :
    run (unit (dilate k n)) U 0 (connector p) =
      CenteredWords.read (unit (dilate k n)) U 0 a := by
  rw [he,run, h.run_eq _ _ ?_, run_one,mul_one]
  intro l r hw
  change _ ≠ 0
  simpa only [lengthVec,List.map_cons,List.sum_cons,zero_add] using
    prefix_zero (n := n) hp (u := a::l) (v := r) (by rw [he,hw]; rfl) (by simp)

omit [∀ i, NeZero (n i)] in
private theorem straight_miss {U : Field (Box n) E} (h : Agree {0} U 1)
    (x : Box n) (a : Letter) (d : ℕ)
    (hx : ∀ j ≤ d, x + j • delta (unit n) a ≠ 0) :
    run (unit n) U x (List.replicate d a) = 1 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have hh (j : ℕ) (hj : j ≤ d) : x + delta (unit n) a + j • delta (unit n) a ≠ 0 := by
      simpa only [add_smul,one_smul,add_comm (_ • _),← add_assoc] using
        hx (j+1) (by omega)
    rw [List.replicate_succ,run,ih _ hh,h.read_eq x a
      (by simpa using hx 0 (by omega)) (by simpa using hh 0 (by omega))]
    simp [CenteredWords.read]

omit [∀ i, NeZero (n i)] in
private theorem straight_hit {U : Field (Box n) E} (h : Agree {0} U 1)
    (x : Box n) (a : Letter) (d l : ℕ) (hl : l < d)
    (hx : ∀ j ≤ d, x + j • delta (unit n) a = 0 ↔ j = l) :
    run (unit n) U x (List.replicate d a) =
      (if l = 0 then 1 else (CenteredWords.read (unit n) U 0 (back a))⁻¹) *
        CenteredWords.read (unit n) U 0 a := by
  induction d generalizing x l with
  | zero => omega
  | succ d ih =>
    have hh (j : ℕ) (hj : j ≤ d) : x + delta (unit n) a + j • delta (unit n) a = 0 ↔ j+1 = l := by
      simpa only [add_smul,one_smul,add_comm (_ • _),← add_assoc] using
        hx (j+1) (by omega)
    rw [List.replicate_succ,run]
    cases l with
    | zero =>
      rw [straight_miss h _ _ d (fun j hj => mt (hh j hj).mp (by omega))]
      have hz : x = 0 := by simpa using (hx 0 (by omega)).mpr rfl
      simp [hz]
    | succ l =>
      have hn : x ≠ 0 := by simpa using (hx 0 (by omega))
      rw [ih _ l (by omega) (by simpa using hh), ite_eq_right (by omega : l+1 ≠ 0)]
      by_cases hl' : l = 0
      · subst l
        have h0 : x + delta (unit n) a = 0 := by simpa using (hh 0 (by omega)).mpr rfl
        have hb : (CenteredWords.read (unit n) U 0 (back a))⁻¹ =
            CenteredWords.read (unit n) U x a := by
          conv => lhs; rw [← h0]
          rcases a with ⟨i,_|_⟩ <;> simp [CenteredWords.read,delta,back,← sub_eq_add_neg]
        rw [ite_eq_left rfl,one_mul,hb]
      · have hy : x + delta (unit n) a ≠ 0 := by simpa [hl'] using hh 0 (by omega)
        rw [ite_eq_right hl',h.read_eq x a hn hy]
        simp [CenteredWords.read]

variable (hn : ∀ i, 2 ≤ n i)
include hn

omit [∀ i, NeZero (n i)] in
private theorem at_zero (u : Word) (hu : lengthVec basis u ∈ tile k) (a : Letter)
    {j : ℕ} (hj : j ≤ 2*k+1) :
    lengthVec (unit (dilate k n)) u + j • delta (unit (dilate k n)) a = 0 ↔
      lengthVec basis u = step a.1 (-sign a * j) := by
  have he (i : Axis) :
      (lengthVec (unit (dilate k n)) u + j • delta (unit (dilate k n)) a) i =
        ((lengthVec basis u i - step a.1 (-sign a * j) i : ℤ) : ZMod (dilate k n i)) := by
    rw [Pi.add_apply, length_cast, Pi.smul_apply, nsmul_eq_mul]
    rcases a with ⟨l,_|_⟩ <;> by_cases hi : i = l <;>
      simp [sign,step,delta,unit,hi,sub_eq_add_neg]
  constructor
  · intro hm
    funext i
    have hz := congrFun hm i
    rw [he, Pi.zero_apply,ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    refine sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hz ?_)
    have hl : 4*k+2 ≤ dilate k n i :=
      calc
        _ = (2*k+1)*2 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ (hn i)
    have hv := mem_tile.mp hu i
    unfold step
    rcases sign_cases a with hs|hs <;> rw [hs] <;> split <;>
      (try simp only [neg_mul, neg_neg, one_mul]) <;> omega
  · intro hm
    funext i
    rw [he,hm,sub_self,Int.cast_zero,Pi.zero_apply]

omit [∀ i, NeZero (n i)] in
private theorem other_connector (h : Agree {0} U 1) (hp : p ∈ paths k) (a : Letter) :
    run (unit (dilate k n)) U (vector (unit (dilate k n)) k a) (connector p) = 1 := by
  rw [h.run_eq _ _ ?_,run_one]
  intro u v he
  change _ ≠ 0
  rw [add_comm]
  have hu := prefix_tile hp he
  intro hh
  have ha := congrFun ((at_zero hn u hu a le_rfl).mp hh) a.1
  have hv := mem_tile.mp hu a.1
  rcases sign_cases a with hs|hs <;> simp [step,hs] at ha <;> omega

omit [∀ i, NeZero (n i)] in
private theorem return_iff (hp : p ∈ paths k) (a : Letter) {j : ℕ} (hj : j ≤ 2*k+1) :
    lengthVec (unit (dilate k n)) (connector p) + j • delta (unit (dilate k n)) a = 0 ↔
      p.1 = step a.1 (-sign a * j) := by
  rw [at_zero hn _ (by rw [displacement]; exact (mem_product.mp hp).1) a hj,displacement]

omit [∀ i, NeZero (n i)] in
private theorem cross_hit (h : Agree {0} U 1) (hp : p ∈ paths k) (a : Letter)
    {l : ℕ} (hl : l ≤ k) (he : p.1 = step a.1 (-sign a * l)) :
    run (unit (dilate k n)) U (lengthVec (unit (dilate k n)) (connector p)) (cross k a) =
      (if l = 0 then 1 else (CenteredWords.read (unit (dilate k n)) U 0 (back a))⁻¹) *
        CenteredWords.read (unit (dilate k n)) U 0 a := by
  apply straight_hit h _ _ _ l (by omega)
  intro j hj
  rw [return_iff hn hp a hj,he]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have := congrFun h a.1
  rcases sign_cases a with hs|hs <;> simp [step,hs] at this <;> omega

omit [∀ i, NeZero (n i)] in
private theorem cross_miss (h : Agree {0} U 1) (hp : p ∈ paths k) (a : Letter)
    (hz : p.1 ≠ 0) (hr : p ∉ reversals k a.1 (-sign a)) :
    run (unit (dilate k n)) U (lengthVec (unit (dilate k n)) (connector p)) (cross k a) = 1 := by
  apply straight_miss h
  intro j hj
  rw [ne_eq,return_iff hn hp a hj]
  intro he
  have hl : j ≤ k := by
    have hm := mem_tile.mp (mem_product.mp hp).1 a.1
    rw [he] at hm
    rcases sign_cases a with hs|hs <;> simp [step,hs] at hm <;> omega
  have hj' : j ≠ 0 := by
    intro he'
    apply hz
    rw [he,he']
    funext i
    simp [step]
  exact hr (mem_product.mpr ⟨mem_image.mpr
    ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,he.symm⟩,mem_univ _⟩)

omit hn [∀ i, NeZero (n i)] in
private theorem departure (hp : p ∈ paths k) (hz : p.1 ≠ 0) :
    ∃ b w, connector p = b::w ∧ p ∈ hitting k (direction (slot b)) := by
  cases he : connector p with
  | nil => exact False.elim (hz (by rw [← displacement p,he]; rfl))
  | cons b w =>
    refine ⟨b,w,rfl,mem_filter.mpr ⟨mem_moved.mpr ⟨hz,(mem_product.mp hp).1⟩,?_⟩⟩
    rw [slot_eq]
    simpa [lengthVec] using prefix_visits p [b] w he

omit hn [∀ i, NeZero (n i)] in
private theorem unique_departure {i j : Fin 8} (hi : p ∈ hitting k (direction i))
    (hj : p ∈ hitting k (direction j)) : i = j :=
  card_le_one.mp (encounters_le_one first_ne p) i
    (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) j
    (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)

omit hn [∀ i, NeZero (n i)] in
theorem slot_injective : Function.Injective slot := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> have hh := congrArg Fin.val h <;>
    simp [slot] at hh ⊢ <;> omega

/-- An empty translate or an axial return gives just the requested
outward value. On every other path only the initial departure remains. -/
theorem ordered_path (h : Agree {0} U 1) (hp : p ∈ paths k) (a : Letter) :
    let out := CenteredWords.read (unit (dilate k n)) U 0
    let y := path (unit (dilate k n)) k U 0 a p
    if p.1 = 0 ∨ p ∈ reversals k a.1 (-sign a) then y = out a
    else ∃ b, p ∈ hitting k (direction (slot b)) ∧ y = out b := by
  simp only [path,zero_add,other_connector hn h hp,inv_one,mul_one]
  by_cases hz : p.1 = 0
  · have hc : connector p = [] := by
      by_contra hh
      exact prefix_ne (p := p) (u := connector p) (v := []) (by simp) hh
        ((displacement p).trans hz)
    have hh := cross_hit hn h hp a (Nat.zero_le k) (by rw [hz]; funext i; simp [step])
    rw [hh]
    simp [hc,hz,run]
  obtain ⟨b,w,he,hd⟩ := departure hp hz
  rw [connector_head h hp he]
  by_cases hr : p ∈ reversals k a.1 (-sign a)
  · have hs : -sign a = 1 ∨ -sign a = -1 := by rcases sign_cases a with h|h <;> simp [h]
    have he' : b = back a := by
      apply slot_injective
      refine unique_departure hd ?_
      rw [slot_eq, ← back_step]
      exact reversal_departure k a.1 hs hr
    obtain ⟨l,hl,hr'⟩ := mem_image.mp (mem_product.mp hr).1
    obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
    have hh := cross_hit hn h hp a (show l.toNat ≤ k by omega)
      (by rw [Int.toNat_of_nonneg (by omega : 0 ≤ l)]; exact hr'.symm)
    rw [hh,ite_eq_right (by omega : l.toNat ≠ 0), he',mul_inv_cancel_left]
    simp [hr]
  · rw [cross_miss hn h hp a hz hr, mul_one, ite_eq_right (not_or.mpr ⟨hz,hr⟩)]
    exact ⟨b,hd,rfl⟩

omit hn [∀ i, NeZero (n i)] in
theorem slot_bijective : Function.Bijective slot :=
  (Fintype.bijective_iff_injective_and_card slot).2 ⟨slot_injective,by decide⟩

def order : Letter ≃ Fin 8 := Equiv.ofBijective slot slot_bijective

def heads (U : Field (Box n) SU2) (j : Fin 8) :=
  quaternion (CenteredWords.read (unit n) U 0 (order.symm j))

omit hn [∀ i, NeZero (n i)] in
@[simp] theorem heads_slot (U : Field (Box n) SU2) (a : Letter) :
    heads U (slot a) = quaternion (CenteredWords.read (unit n) U 0 a) :=
  congrArg (fun b => quaternion (CenteredWords.read (unit n) U 0 b)) (order.symm_apply_apply a)

variable {V : Field (Box (dilate k n)) SU2}

theorem value (h : Agree {0} V 1) (hp : p ∈ paths k) (a : Letter) :
    quaternion (path (unit (dilate k n)) k V 0 a p) =
      centralTerm k (heads V) (slot a) a.1 (-sign a) p := by
  have he := ordered_path hn h hp a
  unfold centralTerm
  dsimp only at he
  split
  next hh => rw [ite_eq_left hh] at he; rw [he,heads_slot]
  next hh =>
    rw [ite_eq_right hh] at he
    obtain ⟨b,hb,hb'⟩ := he
    rw [sum_eq_single (slot b)]
    · rw [ite_eq_left hb,heads_slot,hb']
    · intro j _ hj
      exact ite_eq_right (fun hj' => hj (unique_departure hj' hb))
    · simp

/-- Exact central row of the averaged group-valued path rule, for a
field that equals one on all links disjoint from the origin. -/
theorem row (h : Agree {0} V 1) (a : Letter) :
    mean (unit (dilate k n)) k V 0 a =
      centralMean k (heads V) (slot a) (slot (back a)) := by
  have hs : -sign a = 1 ∨ -sign a = -1 := by rcases sign_cases a with he|he <;> simp [he]
  rw [← central_average k (heads V) _ _ a.1 hs ((back_step a).trans (slot_eq (back a)).symm)]
  exact congrArg _ (sum_congr rfl fun p hp => value hn h hp a)

theorem row_antipodal (h : Agree {0} V 1)
    (hv : ∀ a, heads V (slot (back a)) = -heads V (slot a)) (a : Letter) :
    mean (unit (dilate k n)) k V 0 a =
      ((2*(k:ℝ)+1)^3)⁻¹ • quaternion (CenteredWords.read (unit (dilate k n)) V 0 a) := by
  have hz : ∑ j, heads V j = 0 := by
    rw [← order.sum_comp]
    change ∑ a : Axis × Bool, heads V (slot a) = 0
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro i _
    have hi : heads V (slot (i,true)) = -heads V (slot (i,false)) := hv (i,false)
    rw [Fintype.sum_bool,hi,neg_add_cancel]
  rw [row hn h,antipodal k hz (hv a),heads_slot]

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.StarPaths
