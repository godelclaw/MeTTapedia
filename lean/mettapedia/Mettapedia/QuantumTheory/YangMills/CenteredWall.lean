import Mettapedia.QuantumTheory.YangMills.CenteredExterior

/-!
# Independent wall links in the centered path average

Each retained row has a fine link on a cell wall which occurs only
in that row. The total weight of paths using the link is the inverse
transverse volume. All those paths give the same ordered product.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Wall

open CenteredConnectors CenteredWords
open WilsonPathDispersion (Word Letter)
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (quaternion quaternion_injective norm_quaternion)
open CenteredTileBound (point connector_point)
open Exterior (length_cast)

variable {n : Axis → ℕ} {k : ℕ}

def middle (k : ℕ) (n : Axis → ℕ) (l : Box n × Axis) : Box (dilate k n) × Axis :=
  (anchor k n l.1 + k • unit (dilate k n) l.2,l.2)

def links (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :=
  univ.image (middle k n)

def Along (i : Axis) (z : Site) := ∀ j, j ≠ i → z j = 0

def axial (k : ℕ) (i : Axis) : Finset Choice :=
  (Fintype.piFinset fun j => if j = i then Icc (-(k:ℤ)) k else ({0} : Finset ℤ)) ×ˢ univ

theorem mem_axial (i : Axis) (p : Choice) :
    p ∈ axial k i ↔ p ∈ paths k ∧ Along i p.1 := by
  simp only [paths,axial,mem_product,mem_univ,and_true,Fintype.mem_piFinset,mem_tile,Along]
  constructor
  · intro h
    constructor
    · intro j
      by_cases hj : j = i
      · simpa [hj] using h j
      · have : p.1 j = 0 := by simpa [hj] using h j
        omega
    · intro j hj
      simpa [hj] using h j
  · rintro ⟨h,hh⟩ j
    by_cases hj : j = i
    · simpa [hj] using h j
    · simp [hj,hh j hj]

theorem axial_card (k : ℕ) (i : Axis) : #(axial k i) = (2*k+1)*24 := by
  rw [axial,card_product,Fintype.card_piFinset,prod_eq_single i]
  · simp only [ite_true,Int.card_Icc,card_univ,Fintype.card_perm,Fintype.card_fin,Axis]
    congr 1
    omega
  · intros j _ hj
    simp [hj]
  · simp

private theorem letters {i : Axis} {p : Choice} (hp : Along i p.1)
    (a : Letter) (ha : a ∈ connector p) : a.1 = i := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ha
  have hn := (List.mem_replicate.mp hj).1
  have : j = i := by
    by_contra he
    simp [hp j he] at hn
  rw [(List.mem_replicate.mp hj).2]
  exact this

section Straight
open CenteredTileBound (rect gap swap split_rect repeated reference)
variable {X : Type} [AddCommGroup X]

private lemma equal_side (e : Axis → X) (U : Field X SU2) (x : X) (i : Axis)
    (w : Word) (hw : ∀ a ∈ w, a.1 = i) :
    rect e U x w (cross k (i,false)) ≤ 0 := by
  induction w generalizing x with
  | nil => simp
  | cons a t ih =>
    refine (split_rect ..).trans (add_nonpos ?_ (ih _ (fun b hb => hw b (by simp [hb]))))
    rw [swap]
    apply (repeated ..).trans
    apply sum_nonpos
    intro j _
    have hi := hw a (by simp)
    rcases a with ⟨r,_|_⟩ <;> change r = i at hi <;> subst r <;>
      simp [rect,run,lengthVec,delta,CenteredWords.read,gap,sub_eq_add_neg,add_assoc]

theorem straight (e : Axis → X) (U : Field X SU2) (x : X) {i : Axis}
    {p : Choice} (hp : Along i p.1) :
    path e k U x (i,false) p = run e U x (cross k (i,false)) := by
  have h := equal_side (k := k) e U x i _ (letters hp)
  rw [← reference,gap] at h
  exact quaternion_injective (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _))))
end Straight

variable [∀ i, NeZero (n i)]

theorem middle_inj (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)] :
    Function.Injective (middle k n) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨e,rfl⟩ := Prod.mk.inj h
  exact Prod.ext (anchor_inj k n (add_right_cancel e)) rfl


private def digit (k : ℕ) (n : Axis → ℕ) (i : Axis) :=
  ZMod.castHom (dvd_mul_right (2*k+1) (n i)) (ZMod (2*k+1))

private theorem zero_digit (x : Box n) (i : Axis) :
    digit k n i (anchor k n x i) = 0 := by
  have he (j : ℤ) : scale (2*k+1) (n i) j =
      ((2*k+1 : ℕ) : ZMod ((2*k+1)*n i)) * j := by simp [scale]
  have hx := he ((x i).val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hx
  rw [anchor,hx,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

private theorem at_wall {x : Box (dilate k n)} {i : Axis} (h : (x,i) ∈ links k n) (j : Axis) :
    digit k n j (x j) = if j = i then k else 0 := by
  obtain ⟨⟨y,r⟩,_,he⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  change digit k n j ((anchor k n y + k • unit (dilate k n) r) j) = _
  by_cases hj : j = r <;> simp [zero_digit,unit,hj]

private lemma off_transverse (x : Box n) {i : Axis} {z : Site} (hz : z ∈ tile k)
    (ht : ¬ Along i z) (m : ℕ) :
    (point k n x z + m • unit (dilate k n) i,i) ∉ links k n := by
  intro h
  apply ht
  intro j hj
  have he := at_wall h j
  simp [point,unit,zero_digit,hj] at he
  rw [← Int.cast_zero (R := ZMod (2*k+1)),ZMod.intCast_eq_intCast_iff_dvd_sub,zero_sub,dvd_neg] at he
  have hm := mem_tile.mp hz j
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)

theorem off_middle (x : Box n) (i : Axis) {m : ℕ} (hm : m ≤ 2*k) (h : m ≠ k) :
    (anchor k n x + m • unit (dilate k n) i,i) ∉ links k n := by
  intro hl
  have he := at_wall hl i
  simp [unit,zero_digit] at he
  rw [← Int.cast_natCast (R := ZMod (2*k+1)) m,← Int.cast_natCast (R := ZMod (2*k+1)) k,ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

private lemma inside (x : Box n) (i : Axis) {z : Site}
    (hl : -(k:ℤ) ≤ z i) (hu : z i < k) : (point k n x z,i) ∉ links k n := by
  intro h
  have he := at_wall h i
  simp only [point,Pi.add_apply,map_add,zero_digit,zero_add,map_intCast,ite_true] at he
  rw [← Int.cast_natCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

variable {E : Type*} [Group E]
variable {U V : Field (Box (dilate k n)) E}

def Same (k : ℕ) (n : Axis → ℕ) [∀ i, NeZero (n i)]
    (U V : Field (Box (dilate k n)) E) : Prop :=
  ∀ l, l ∉ links k n → U l = V l

omit [∀ i, NeZero (n i)] in
private lemma compare_run (x : Box (dilate k n)) (w : Word)
    (h : ∀ l a t, w = l ++ a::t → let y := x + lengthVec (unit (dilate k n)) l
      CenteredWords.read (unit (dilate k n)) U y a = CenteredWords.read (unit (dilate k n)) V y a) :
    run (unit (dilate k n)) U x w = run (unit (dilate k n)) V x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a t ih =>
    rw [run,run,show CenteredWords.read (unit (dilate k n)) U x a = _
      by simpa [lengthVec] using h [] a t rfl]
    congr 1
    apply ih
    intro l b s he
    simpa only [lengthVec,List.map_cons,List.sum_cons,add_assoc] using
      h (a::l) b s (by rw [he];rfl)

theorem Same.connector_eq (h : Same k n U V) (x : Box n) {p : Choice} (hp : p ∈ paths k) :
    run (unit (dilate k n)) U (anchor k n x) (connector p) =
    run (unit (dilate k n)) V (anchor k n x) (connector p) := by
  apply compare_run
  rintro l ⟨i,f⟩ t he
  let z := lengthVec basis l
  have ha := (prefix_visits p l _ he i).1
  have hh : connector p = (l ++ [(i,f)]) ++ t := by simp [he]
  have hb := (prefix_visits p _ _ hh i).1
  have hu := mem_tile.mp (mem_product.mp hp).1 i
  have hz : anchor k n x + lengthVec (unit (dilate k n)) l = point k n x z := by
    funext j
    rw [Pi.add_apply,length_cast]
    rfl
  dsimp only
  rw [hz]
  change (0 ≤ z i ∧ z i ≤ p.1 i ∨ p.1 i ≤ z i ∧ z i ≤ 0) at ha
  cases f
  · have hj : lengthVec basis (l ++ [(i,false)]) i = z i + 1 := by
      simp [lengthVec,z,delta,basis]
    rw [hj] at hb
    change U (point k n x z,i) = V _
    exact h _ (inside _ i (by omega) (by omega))
  · have hj : lengthVec basis (l ++ [(i,true)]) i = z i - 1 := by
      simp [lengthVec,z,delta,basis,sub_eq_add_neg]
    rw [hj] at hb
    have hm : point k n x z - unit (dilate k n) i = point k n x (z-basis i) := by
      funext j
      by_cases he : j = i <;> simp [point,unit,basis,he,← add_sub_assoc]
    simp only [CenteredWords.read,ite_true,hm]
    have : (z-basis i) i = z i-1 := by simp [basis]
    exact congrArg Inv.inv (h _ (inside _ i (by omega) (by omega)))

omit [∀ i, NeZero (n i)] in
private lemma line (x : Box (dilate k n)) (i : Axis) (m : ℕ)
    (h : ∀ j < m, U (x + j • unit (dilate k n) i,i) = V (x + j • unit (dilate k n) i,i)) :
    run (unit (dilate k n)) U x (List.replicate m (i,false)) =
    run (unit (dilate k n)) V x (List.replicate m (i,false)) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have hz : U (x,i) = V (x,i) := by simpa using h 0 (Nat.zero_lt_succ _)
    simp only [List.replicate_succ,run,CenteredWords.read,delta,Bool.false_eq_true,↓reduceIte,hz]
    congr 1
    apply ih
    intro j hj
    simpa only [succ_nsmul,← add_assoc,add_right_comm x] using h (j+1) (by omega)

theorem Same.path_eq (h : Same k n U V) (x : Box n) (i : Axis)
    {p : Choice} (hp : p ∈ paths k) (ht : ¬ Along i p.1) :
    path (unit (dilate k n)) k U (anchor k n x) (i,false) p =
    path (unit (dilate k n)) k V (anchor k n x) (i,false) p := by
  have he : anchor k n (x + unit n i) = anchor k n x + vector (unit (dilate k n)) k (i,false) :=
    (rectangle k n).step x i
  simp only [path,connector_point,← he,h.connector_eq _ hp]
  rw [cross,line (U := U) (V := V) _ _ _ (fun j _ =>
    h _ (off_transverse x (mem_product.mp hp).1 ht j))]


omit [∀ i, NeZero (n i)] in
private lemma line_cut (x : Box (dilate k n)) (i : Axis) (m l : ℕ) :
    let e := unit (dilate k n)
    let w (a : ℕ) := List.replicate a (i,false)
    run e U x (w (m+l)) = run e U x (w m) * run e U (x + m • e i) (w l) := by
  dsimp only
  induction m generalizing x with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,run,run,ih,mul_assoc]
    simp only [delta,Bool.false_eq_true,↓reduceIte,succ_nsmul,add_assoc,
      add_comm (unit (dilate k n) i)]

def start (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) E) (l : Box n × Axis) :=
  run (unit (dilate k n)) U (anchor k n l.1) (List.replicate k (l.2,false))

def strand (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) E) (l : Box n × Axis) :=
  run (unit (dilate k n)) U (anchor k n l.1) (cross k (l.2,false))

theorem Same.start_eq (h : Same k n U V) (l : Box n × Axis) :
    start k n U l = start k n V l :=
  line _ _ _ (fun j hj => h _ (off_middle l.1 l.2 (by omega) (by omega)))

theorem Same.strand_eq (h : Same k n U V) (l : Box n × Axis) (g : E)
    (hu : U (middle k n l) =
      (start k n V l)⁻¹ * g * start k n V l * V (middle k n l)) :
    strand k n U l = g * strand k n V l := by
  let e := unit (dilate k n)
  let x := anchor k n l.1
  let tail (W : Field (Box (dilate k n)) E) :=
    run e W (x+k • e l.2+e l.2) (List.replicate k (l.2,false))
  have hs (W : Field (Box (dilate k n)) E) :
      strand k n W l = start k n W l * (W (middle k n l) * tail W) := by
    unfold strand cross
    rw [show 2*k+1 = k+(k+1) by omega,line_cut]
    dsimp only
    rw [List.replicate_succ,run]
    rfl
  have ht : tail U = tail V := by
    apply line
    intro j hj
    apply h
    rw [show ∀ z : Box (dilate k n), x + k • z + z + j • z = x + (k+1+j) • z
      by intro z;rw [add_smul,succ_nsmul];abel]
    exact off_middle l.1 l.2 (by omega) (by omega)
  rw [hs,hs,h.start_eq,hu,ht]
  group

def fraction (k : ℕ) : ℝ := ((2*k+1:ℕ) : ℝ)⁻¹ ^ 3

theorem fraction_pos (k : ℕ) : 0 < fraction k := by unfold fraction; positivity

theorem fraction_le {k : ℕ} (hk : 1 ≤ k) : fraction k ≤ 1/27 := by
  unfold fraction
  rw [inv_pow,inv_eq_one_div,one_div_le_one_div (by positivity) (by norm_num)]
  exact_mod_cast (show 27 ≤ (2*k+1)^3 from Nat.pow_le_pow_left (show 3 ≤ 2*k+1 by omega) 3)

def rest (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (l : Box n × Axis) : ℍ :=
  (#(paths k) : ℝ)⁻¹ • ∑ p ∈ paths k \ axial k l.2,
    quaternion (path (unit (dilate k n)) k U (anchor k n l.1) (l.2,false) p)

private lemma ratio (k : ℕ) (i : Axis) :
    (#(paths k) : ℝ)⁻¹ * #(axial k i) = fraction k := by
  rw [paths_card,axial_card,fraction]
  push_cast
  field_simp

theorem norm_rest (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (l : Box n × Axis) : ‖rest k n U l‖ ≤ 1 - fraction k := by
  have hp : (0:ℝ) < #(paths k) := by rw [paths_card]; positivity
  have hh : axial k l.2 ⊆ paths k := fun p h => ((mem_axial _ _).mp h).1
  rw [rest,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← ratio k l.2]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (#(paths k) : ℝ)⁻¹)).trans ?_
  simp only [norm_quaternion,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hh,
    Nat.cast_sub (card_le_card hh)]
  rw [mul_sub,inv_mul_cancel₀ hp.ne']

theorem rest_eq {U V : Field (Box (dilate k n)) SU2} (h : Same k n U V)
    (l : Box n × Axis) : rest k n U l = rest k n V l := by
  unfold rest
  refine congrArg ((#(paths k) : ℝ)⁻¹ • ·) ?_
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp,hh⟩ := mem_sdiff.mp hp
  exact congrArg quaternion (h.path_eq _ _ hp (fun ht => hh ((mem_axial _ _).mpr ⟨hp,ht⟩)))

/-- The selected strand and the other paths reconstruct the original
center, including all connector orders and translates. -/
theorem center (k : ℕ) (n : Axis → ℕ) (U : Field (Box (dilate k n)) SU2)
    (l : Box n × Axis) :
    (rectangle k n).center U l = rest k n U l + fraction k • quaternion (strand k n U l) := by
  have hh : axial k l.2 ⊆ paths k := fun p h => ((mem_axial _ _).mp h).1
  change WilsonCenteredPaths.average k (fun p =>
    quaternion (path (unit (dilate k n)) k U (anchor k n l.1) (l.2,false) p)) = _
  rw [WilsonCenteredPaths.average,← sum_sdiff hh,smul_add]
  refine congrArg (rest k n U l + ·) ?_
  rw [sum_congr rfl (g := fun _ => quaternion (strand k n U l))
    (fun p hp => congrArg quaternion (straight _ _ _ ((mem_axial _ _ |>.mp hp).2))),
    sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,ratio]

private theorem parallel (hk : 1 ≤ k) (x : Box (dilate k n)) {i j : Axis} (h : i ≠ j)
    (hx : (x,i) ∈ links k n) : (x + unit (dilate k n) j,i) ∉ links k n := by
  intro hy
  have ha := at_wall hx j
  have hb := at_wall hy j
  have hi : NeZero (2*k+1) := ⟨by omega⟩
  have : Fact (1 < 2*k+1) := ⟨by omega⟩
  simp [unit,h.symm] at ha hb
  simp [ha] at hb

private theorem perpendicular (hk : 1 ≤ k) (x : Box (dilate k n)) {i j : Axis} (h : i ≠ j)
    (hx : (x,i) ∈ links k n ∨ (x + unit (dilate k n) j,i) ∈ links k n) :
    (x,j) ∉ links k n ∧ (x + unit (dilate k n) i,j) ∉ links k n := by
  have he : digit k n i (x i) = k := by
    rcases hx with hi|hi <;> simpa [unit,h] using at_wall hi i
  have hn (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 2*k) : (r : ZMod (2*k+1)) ≠ 0 := by
    intro hz
    have := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at this
    omega
  constructor
  · intro hm
    exact hn k hk (by omega) (by simpa [he,h] using at_wall hm i)
  · intro hm
    exact hn (k+1) (by omega) (by omega) (by simpa [unit,he,h] using at_wall hm i)

/-- Any plaquette has at most one selected occurrence, even when the
coarse box has just one site in some direction. -/
theorem sparse (hk : 1 ≤ k) (x : Box (dilate k n)) {i j : Axis} (h : i ≠ j) :
    let e := unit (dilate k n)
    let S := links k n
    ((x,i) ∉ S ∧ (x+e j,i) ∉ S ∧ ((x,j) ∉ S ∨ (x+e i,j) ∉ S)) ∨
    ((x,j) ∉ S ∧ (x+e i,j) ∉ S ∧ ((x,i) ∉ S ∨ (x+e j,i) ∉ S)) := by
  by_cases hx : (x,i) ∈ links k n ∨ (x + unit (dilate k n) j,i) ∈ links k n
  · obtain ⟨ha,hb⟩ := perpendicular hk x h hx
    exact Or.inr ⟨ha,hb,or_iff_not_imp_left.mpr fun hn => parallel hk x h (not_not.mp hn)⟩
  · exact Or.inl ⟨(not_or.mp hx).1,(not_or.mp hx).2,
      or_iff_not_imp_left.mpr fun hn => parallel hk x h.symm (not_not.mp hn)⟩

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.Wall
