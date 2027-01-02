import Mettapedia.QuantumTheory.YangMills.CenteredExterior

/-!
# Ordered paths through a single centered vertex

Changes to the eight outward links act by a single left factor
on each ordered path from the center, at arbitrary background.
A translated straight segment can return to the center only on
the opposite axis. Its first passage cancels the entire connector
in group order.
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

variable {W : Field (Box (dilate k n)) E}

theorem connector_tail (h : Agree {0} U W) (hp : p ∈ paths k)
    {a : Letter} {w : Word} (he : connector p = a :: w) :
    run (unit _) U (0 + delta (unit _) a) w =
      run (unit _) W (0 + delta (unit _) a) w := by
  apply h.run_eq
  intro l r hw
  change _ ≠ 0
  simpa only [lengthVec,List.map_cons,List.sum_cons,zero_add] using
    prefix_zero (n := n) hp (u := a::l) (v := r) (by rw [he,hw]; rfl) (by simp)

theorem connector_head (h : Agree {0} U 1) (hp : p ∈ paths k)
    {a : Letter} {w : Word} (he : connector p = a :: w) :
    run (unit _) U 0 (connector p) = CenteredWords.read (unit _) U 0 a := by
  rw [he,run,connector_tail h hp he,run_one,mul_one]

omit [∀ i, NeZero (n i)] in
private theorem straight_miss {U W : Field (Box n) E} (h : Agree {0} U W)
    (x : Box n) (a : Letter) (d : ℕ)
    (hx : ∀ j ≤ d, x + j • delta (unit n) a ≠ 0) :
    run (unit n) U x (List.replicate d a) =
      run (unit n) W x (List.replicate d a) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have hh (j : ℕ) (hj : j ≤ d) : x + delta (unit n) a + j • delta (unit n) a ≠ 0 := by
      simpa only [add_smul,one_smul,add_comm (_ • _),← add_assoc] using
        hx (j+1) (by omega)
    rw [List.replicate_succ,run,run,ih _ hh,h.read_eq x a
      (by simpa using hx 0 (by omega)) (by simpa using hh 0 (by omega))]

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
private theorem other_connector (h : Agree {0} U W) (hp : p ∈ paths k) (a : Letter) :
    run (unit (dilate k n)) U (vector (unit (dilate k n)) k a) (connector p) =
      run (unit _) W (vector (unit _) k a) (connector p) := by
  apply h.run_eq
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
private theorem cross_miss (h : Agree {0} U W) (hp : p ∈ paths k) (a : Letter)
    (hz : p.1 ≠ 0) (hr : p ∉ reversals k a.1 (-sign a)) :
    run (unit (dilate k n)) U (lengthVec (unit (dilate k n)) (connector p)) (cross k a) =
      run (unit _) W (lengthVec (unit _) (connector p)) (cross k a) := by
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


omit hn [∀ i, NeZero (n i)] in
private lemma axial_word (a : Letter) (l : ℕ)
    (he : p.1 = step a.1 (-sign a * l)) :
    connector p = List.replicate l (back a) := by
  have ha (d : Letter) (hd : d ∈ connector p) : d = back a := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hd
    rw [he] at hi
    have hu := List.mem_replicate.mp hi
    by_cases h : i = a.1
    · subst i
      rw [hu.2]
      rcases a with ⟨i,_|_⟩ <;> simp [step,sign,WilsonPathDispersion.back] at hu ⊢
      omega
    · simp [step,h] at hu
  have hr : connector p = List.replicate (connector p).length (back a) :=
    List.eq_replicate_iff.mpr ⟨rfl,ha⟩
  have ht := displacement p
  rw [hr,he,lengthVec,List.map_replicate,List.sum_replicate,← back_step] at ht
  have hh := congrFun ht a.1
  rcases sign_cases a with h|h <;> simp [step,h] at hh <;> exact hr.trans (by congr 1)

omit hn [∀ i, NeZero (n i)] in
private lemma straight_join {X : Type*} [AddCommGroup X] (e : Axis → X) (F : Field X E)
    (x : X) (a : Letter) (l r : ℕ) :
    run e F x (List.replicate (l+r) a) =
      run e F x (List.replicate l a) * run e F (x + l • delta e a) (List.replicate r a) := by
  induction l generalizing x with
  | zero => simp [run]
  | succ l ih =>
    rw [Nat.succ_add,List.replicate_succ,run,ih,List.replicate_succ,run,
      add_smul,one_smul,add_comm (_ • _),← add_assoc,mul_assoc]

omit hn [∀ i, NeZero (n i)] in
private lemma cancel_axial {X : Type*} [AddCommGroup X] (e : Axis → X) (F : Field X E)
    (a : Letter) {l : ℕ} (hl : l ≤ k) (he : p.1 = step a.1 (-sign a * l)) :
    run e F 0 (connector p) * run e F (lengthVec e (connector p)) (cross k a) =
      CenteredWords.read e F 0 a *
        run e F (0 + delta e a) (List.replicate (2*k-l) a) := by
  let z := lengthVec e (connector p)
  have hz : z + l • delta e a = 0 := by
    have hh : delta e (back a) = -delta e a := by
      rcases a with ⟨i,_|_⟩ <;> simp [delta,WilsonPathDispersion.back]
    simp [z,axial_word a l he,lengthVec,hh]
  have hs : run e F 0 (connector p) = (run e F z (List.replicate l a))⁻¹ := by
    simpa only [hz,axial_word a l he] using straight_back e F a z l
  change _ * run e F z _ = _
  rw [hs,cross,show 2*k+1 = l + (2*k-l+1) by omega,straight_join,hz,
    inv_mul_cancel_left,List.replicate_succ,run]

omit [∀ i, NeZero (n i)] in
private theorem after_axial (h : Agree {0} U W) (a : Letter) {l : ℕ} :
    run (unit _) U (0 + delta (unit _) a) (List.replicate (2*k-l) a) =
      run (unit _) W (0 + delta (unit _) a) (List.replicate (2*k-l) a) := by
  apply straight_miss h
  intro j hj hh
  have hh' : lengthVec (unit (dilate k n)) [] + (j+1) • delta (unit _) a = 0 := by
    simpa [lengthVec,add_smul,add_comm] using hh
  have he := (at_zero hn [] (k := k) (mem_tile.mpr (by simp [lengthVec]))
    a (by omega : j+1 ≤ 2*k+1)).mp hh'
  have hu := congrFun he a.1
  rcases sign_cases a with hs|hs <;> simp [lengthVec,step,hs] at hu <;> omega

/-- At fixed exterior, each path depends on the incident links
through one outward head multiplied by an unchanged suffix. -/
theorem relative_path (h : Agree {0} U W) (hp : p ∈ paths k) (a : Letter) :
    let out := fun b => CenteredWords.read (unit _) U 0 b *
      (CenteredWords.read (unit _) W 0 b)⁻¹
    let y := path (unit _) k U 0 a p * (path (unit _) k W 0 a p)⁻¹
    if p.1 = 0 ∨ p ∈ reversals k a.1 (-sign a) then y = out a
    else ∃ b, p ∈ hitting k (direction (slot b)) ∧ y = out b := by
  simp only [path,zero_add,other_connector hn h hp]
  split
  next hh =>
    obtain ⟨l,hl,he⟩ : ∃ l : ℕ, l ≤ k ∧ p.1 = step a.1 (-sign a * l) := by
      rcases hh with hz|hr
      · exact ⟨0,Nat.zero_le k,by rw [hz]; funext i; simp [step]⟩
      obtain ⟨l,hl,hr'⟩ := mem_image.mp (mem_product.mp hr).1
      obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
      exact ⟨l.toNat,by omega,by rw [Int.toNat_of_nonneg (by omega : 0 ≤ l)]; exact hr'.symm⟩
    rw [cancel_axial _ U a hl he,cancel_axial _ W a hl he,after_axial hn h a]
    group
  next hh =>
    obtain ⟨hz,hr⟩ := not_or.mp hh
    obtain ⟨b,w,he,hd⟩ := departure hp hz
    refine ⟨b,hd,?_⟩
    rw [cross_miss hn h hp a hz hr,he,run,connector_tail h hp he]
    simp only [run]
    group

/-- An empty translate or an axial return gives just the requested
outward value. On every other path only the initial departure remains. -/
theorem ordered_path (h : Agree {0} U 1) (hp : p ∈ paths k) (a : Letter) :
    let out := CenteredWords.read (unit (dilate k n)) U 0
    let y := path (unit (dilate k n)) k U 0 a p
    if p.1 = 0 ∨ p ∈ reversals k a.1 (-sign a) then y = out a
    else ∃ b, p ∈ hitting k (direction (slot b)) ∧ y = out b := by
  simpa [path,run_one,CenteredWords.read] using relative_path hn h hp a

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
  have hsum := sum_congr (rfl : paths k = paths k) fun p hp => value hn h hp a
  exact congrArg (fun q : ℍ => (#(paths k) : ℝ)⁻¹ • q) hsum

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
