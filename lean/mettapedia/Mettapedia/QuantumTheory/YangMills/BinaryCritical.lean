import Mettapedia.QuantumTheory.YangMills.BinaryTrace
import Mettapedia.QuantumTheory.YangMills.SharedTwist

/-!
# An obstruction from the self-dual sign field

Sum a common twist in two systems. The Fourier multipliers of the
critical binary theory have a volume-independent positive lower bound
on cubes. A small defect of the sum would therefore force the other
system to be almost constant on the twists. In that case the binary
defect is still present in the ordinary partition function.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

namespace Mettapedia.QuantumTheory.YangMills.BinaryTorus

open StrongCouplingCrossing (Plane)
open CenteredConnectors (Axis)
open TwistPlanes (Label perm Touches)
open SU2PurityTest (cube Size mesh)
open TwistDichotomy (System periodic projected share remove delta)
open BinaryFlux (chi hat)

def edgeLabel (p : Plane 4) : Label := fun q => if q = p then 1 else 0

theorem transitive (p q : Plane 4) : ∃ r : Equiv.Perm Axis, perm r p = q := by
  let f := Equiv.swap p.1.1 q.1.1
  let g := Equiv.swap (f p.1.2) q.1.2
  let r := f.trans g
  have ha : f p.1.1 = q.1.1 := Equiv.swap_apply_left _ _
  have hb : f p.1.2 ≠ q.1.1 := by rw [← ha]; exact f.injective.ne (ne_of_lt p.2).symm
  have hu : r p.1.1 = q.1.1 := by
    change g (f p.1.1) = _
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm (ne_of_lt q.2)
  have hv : r p.1.2 = q.1.2 := Equiv.swap_apply_left _ _
  exact ⟨r,by simp [perm,WilsonReflectionPositivity.Lattice.Frame.planeEquiv,
    WilsonReflectionPositivity.Lattice.Frame.planeMap,hu,hv,q.2]⟩

abbrev Y := boxes critical

theorem isotropic (l : ℕ+) (p q : Plane 4) :
    Y (cube l) (edgeLabel p) = Y (cube l) (edgeLabel q) := by
  obtain ⟨r,hr⟩ := transitive p q
  have he : edgeLabel q ∘ perm r = edgeLabel p := by
    funext w
    simp [edgeLabel,← hr]
  rw [← he]
  exact Z_rotate critical (mesh (cube l)) (mesh (cube l)) r (fun _ => rfl) (edgeLabel q)

theorem support_iff : ∀ p q : Plane 4,
    ¬ Touches (other p).1.1 q ∧ ¬ Touches (other p).1.2 q ↔ q = p := by
  unfold Touches
  decide

theorem drop_to_edge {w : Label} {p : Plane 4} (hp : w p ≠ 0) :
    remove (other p).1.2 (remove (other p).1.1 w) = edgeLabel p := by
  funext q
  rw [TwistDichotomy.remove_apply,TwistDichotomy.remove_apply,edgeLabel]
  by_cases h : q = p
  · obtain ⟨hl,hr⟩ := (support_iff _ _).mpr h
    rw [ite_eq_right hr,ite_eq_right hl,ite_eq_left h,h,(TwistPlanes.bit_cases _).resolve_left hp]
  · have hh := mt (support_iff p q).mp h
    by_cases h₁ : Touches (other p).1.1 q
    · simp [h,h₁]
    · have h₂ : Touches (other p).1.2 q := Classical.byContradiction fun h₂ => hh ⟨h₁,h₂⟩
      simp [h,h₂]

theorem max_edge (l : ℕ+) (p : Plane 4) {w : Label} (hw : w ≠ 0) :
    Y (cube l) w ≤ Y (cube l) (edgeLabel p) := by
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hw
  have hh : System Y := system critical critical_pos
  have hv := (hh.drop (other q).1.1 (cube l) w).1.trans
    (hh.drop (other q).1.2 (cube l) _).1
  rw [drop_to_edge (p := q) hq,isotropic l q p] at hv
  exact hv

theorem all_signs (x : Size) : ∑ w, Y x w = 8 * Y x 0 := by
  have hh := congrFun summed x
  change (∑ w, Y x w) / 8 = Y x 0 at hh
  linarith

theorem edge_lower (l : ℕ+) (p : Plane 4) : Y (cube l) 0 ≤ 9 * Y (cube l) (edgeLabel p) := by
  have hi := sum_le_sum (s := univ.erase 0) (f := Y (cube l)) (g := fun _ => Y (cube l) (edgeLabel p))
    (fun w hw => max_edge l p (mem_erase.mp hw).1)
  have hh := sum_erase_add _ (Y (cube l)) (mem_univ 0)
  rw [all_signs] at hh
  rw [sum_const,card_erase_of_mem (mem_univ 0),card_univ,label_card,nsmul_eq_mul] at hi
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at hi
  linarith

theorem factor (x : Size) (w v : Label) : Y x w * Y x v ≤ Y x 0 * Y x (w+v) := by
  simp only [Y,boxes,Z]
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ (B _ _ 0)]
  refine mul_le_mul_of_nonneg_left
    (compare _ critical_pos.le le_rfl critical_lt.le _ _) (by positivity)

def mask (s : Finset (Plane 4)) (w : Label) : Label :=
  fun p => if p ∈ s then w p else 0

theorem mask_add (w : Label) {s : Finset (Plane 4)} {p : Plane 4} (hp : p ∉ s) :
    mask (insert p s) w = mask s w + mask {p} w := by
  funext q
  by_cases h : q = p <;> simp [h,mask,hp]

theorem mask_lower (l : ℕ+) (w : Label) (s : Finset (Plane 4)) :
    Y (cube l) 0 ≤ 9^s.card * Y (cube l) (mask s w) := by
  have hs := system critical critical_pos
  have hx : 0 < Y (cube l) 0 := hs.pos _
  induction s using Finset.induction_on with
  | empty => simp [show mask ∅ w = 0 by ext; simp [mask]]
  | insert p s hp ih =>
    have hu : Y (cube l) 0 ≤ 9 * Y (cube l) (mask {p} w) := by
      rcases TwistPlanes.bit_cases (w p) with he|he
      · have hz : mask {p} w = 0 := by ext q; by_cases h : q = p <;> simp [mask,h,he]
        rw [hz]; linarith
      · have hz : mask {p} w = edgeLabel p := by
          ext q; by_cases h : q = p <;> simp [mask,h,he,edgeLabel]
        rw [hz]; exact edge_lower _ _
    rw [card_insert_of_notMem hp,pow_succ,mask_add w hp]
    apply (mul_le_mul_iff_right₀ hx).mp
    refine le_trans (mul_le_mul ih hu hx.le (hx.le.trans ih)) ?_
    have he := mul_le_mul_of_nonneg_left (factor (cube l) (mask s w) (mask {p} w))
      (show (0:ℝ) ≤ 9^s.card * 9 by positivity)
    linarith only [he]

theorem lower (l : ℕ+) (w : Label) : Y (cube l) 0 ≤ 9^6 * Y (cube l) w := by
  have h := mask_lower l w univ
  rw [card_univ,plane_card,show mask univ w = w by ext; simp [mask]] at h
  exact h

theorem eigen (x : Size) (w : Label) : hat (Y x) w = 8 * Y x (transpose w) := by
  let n := mesh x
  have he := duality n critical_pos.le w
  have hz : hat (B n critical) 0 = 8 * B n critical 0 := by
    simpa only [hat,BinaryFlux.zero_chi,one_mul] using critical_trace n
  rw [fixed,hz] at he
  have hp := B_pos n critical_pos.le
  have hh : hat (B n critical) w = 8 * B n critical (transpose w) :=
    mul_right_cancel₀ hp.ne' (he.trans (by ring))
  change hat (fun a => (Fintype.card (Image n) : ℝ)⁻¹ * B n critical a) w = _
  rw [show hat (fun a => (Fintype.card (Image n) : ℝ)⁻¹ * B n critical a) w =
      (Fintype.card (Image n) : ℝ)⁻¹ * hat (B n critical) w by
        simp only [hat,mul_sum]
        exact sum_congr rfl fun _ _ => by ring,hh]
  exact mul_left_comm _ _ _

variable {W : TwistDichotomy.Boxes}

theorem filtered (x : Size) (w : Label) :
    hat (share Y W x) w = Y x (transpose w) * hat (W x) w := by
  have hc : hat (share Y W x) w = hat (BinaryFlux.conv (Y x) (W x)) w / 8 := by
    simp only [hat,share,BinaryFlux.conv,← mul_div_assoc,← sum_div]
  rw [hc,BinaryFlux.hat_conv,eigen]
  ring

theorem upper (h : System W) (x : Size) : share Y W x 0 ≤ Y x 0 * W x 0 := by
  rw [share,div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
  refine le_trans (sum_le_sum (g := fun w => Y x w * W x 0)
    fun w _ => mul_le_mul_of_nonneg_left (h.upper _ _) ((system _ critical_pos).nonneg x w)) ?_
  rw [← sum_mul,all_signs]
  exact le_of_eq (by ring)

theorem nonzero_mode (h : System W) (x : Size) {w : Label} (hw : w ≠ 0) :
    |hat (W x) w| ≤ 256 * delta (periodic W) x * W x 0 := by
  have he : hat (W x) w = ∑ g, chi w g * (W x g - W x 0) := by
    simp only [hat,mul_sub,sum_sub_distrib,← sum_mul,BinaryFlux.vanish _ hw,zero_mul,sub_zero]
  rw [he]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hi (g : Label) : |chi w g * (W x g-W x 0)| ≤ 4 * delta (periodic W) x * W x 0 := by
    rw [abs_mul,BinaryFlux.chi_abs,one_mul,abs_of_nonpos (sub_nonpos.mpr (h.upper x g))]
    have hh := h.lift x g
    rw [sub_le_comm, le_div_iff₀ (h.pos x)] at hh
    linarith
  refine le_trans (sum_le_sum (s := univ) (fun i _ => hi i)) ?_
  rw [sum_const,card_univ,label_card,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

attribute [local irreducible] TwistDichotomy.share

/-- A loss in the coupled system controls the comparison with the
product of the two ordinary traces at this same volume. -/
theorem inverse (h : System W) (l : ℕ+) :
    Y (cube l) 0 * W (cube l) 0 ≤
      (1 + 256 * 9^6 * delta (periodic (share Y W)) (cube l)) * share Y W (cube l) 0 := by
  let x := cube l
  let Q := share Y W
  have hQ : System Q := (system _ critical_pos).share h
  let c := 256 * 9^6 * delta (periodic Q) x * Q x 0
  have hh (w : Label) (hw : w ≠ 0) : Y x 0 * hat (W x) w ≤ c := by
    have hu := nonzero_mode hQ x hw
    have hf : hat (Q x) w = Y x (transpose w) * hat (W x) w := filtered x w
    rw [hf,abs_mul,abs_of_nonneg ((system _ critical_pos).nonneg x _)] at hu
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      ((system _ critical_pos).nonneg x 0)) ?_
    refine le_trans (mul_le_mul_of_nonneg_right (lower l (transpose w)) (abs_nonneg _)) ?_
    change 9^6 * Y x (transpose w) * |hat (W x) w| ≤ c
    unfold c
    linarith only [hu]
  have h0 : Y x 0 * hat (W x) 0 ≤ 64 * Q x 0 := by
    have he : hat (Q x) 0 = Y x (transpose 0) * hat (W x) 0 := filtered x 0
    rw [map_zero] at he
    rw [← he,hat]
    simp only [BinaryFlux.zero_chi,one_mul]
    exact (sum_le_sum (s := univ) fun i _ => hQ.upper x i).trans_eq (by
      simp only [sum_const,card_univ,label_card,nsmul_eq_mul,Nat.cast_ofNat])
  have hi : ∑ w, Y x 0 * hat (W x) w = 64 * (Y x 0 * W x 0) := by
    have hz := BinaryFlux.invert (W x) 0
    rw [← mul_sum]
    simp only [hat,BinaryFlux.zero_chi,one_mul,label_card,Nat.cast_ofNat] at hz
    unfold hat
    rw [hz,mul_left_comm]
  have hc : 0 ≤ c := by
    have ha := hQ.ordinary.nonneg 0 x
    have hb := hQ.ordinary.first 0 x
    have hd : 0 ≤ delta (periodic Q) x := by linarith
    have hp := hQ.pos x
    unfold c
    positivity
  have hs := sum_le_sum (s := univ.erase 0) (fun w hw => hh w (mem_erase.mp hw).1)
  rw [sum_const,card_erase_of_mem (mem_univ 0),card_univ,label_card,nsmul_eq_mul] at hs
  have hd := sum_erase_add _ (fun w => Y x 0 * hat (W x) w) (mem_univ 0)
  rw [hi] at hd
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at hs
  change Y x 0 * W x 0 ≤ (1 + 256 * 9^6 * delta (periodic Q) x) * Q x 0
  unfold c at *
  linarith only [hs,h0,hd,hc]

/-- Only one inverse estimate, at the smaller of the two boxes, is needed. -/
theorem critical_comparison (h : System W) (l : ℕ+) :
    delta (periodic Y) (cube l) + delta (periodic W) (cube l) ≤
      (1 + 4096 * 9^6) * delta (periodic (share Y W)) (cube l) := by
  let x := cube l
  let y := SU2PurityTest.twice x
  let Q := share Y W
  let ε := delta (periodic Q) x
  have hY : System Y := system critical critical_pos
  have hQ : System Q := hY.share h
  have hd : 0 ≤ ε := by
    unfold ε
    linarith only [hQ.ordinary.nonneg 0 x,hQ.ordinary.first 0 x]
  have hu : 0 < 1 + 256 * 9^6 * ε := by positivity
  have ha := Real.log_le_log (mul_pos (hY.pos x) (h.pos x)) (inverse h l)
  have hb := Real.log_le_log (hQ.pos y) (upper h y)
  change Real.log (Y x 0 * W x 0) ≤ Real.log ((1 + 256 * 9^6 * ε) * Q x 0) at ha
  rw [Real.log_mul (hY.pos x).ne' (h.pos x).ne',Real.log_mul hu.ne' (hQ.pos x).ne'] at ha
  rw [Real.log_mul (hY.pos y).ne' (h.pos y).ne'] at hb
  have he : ε = 16 * Real.log (Q x 0) - Real.log (Q y 0) := rfl
  change 16 * Real.log (Y x 0) - Real.log (Y y 0) +
    (16 * Real.log (W x 0) - Real.log (W y 0)) ≤ (1 + 4096 * 9^6) * ε
  linarith only [ha,hb,he,Real.log_le_sub_one_of_pos hu]

theorem uniform (h : System W) (l : ℕ+) :
    1 / 2^29 < delta (periodic (share Y W)) (cube l) := by
  have hc : 8 * Real.log (24/11) ≤ delta (periodic Y) (cube l) := critical_lower _
  have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 24/11)
  norm_num at he
  linarith only [he,hc,h.ordinary.nonneg 0 (cube l),h.ordinary.first 0 (cube l),
    critical_comparison h l]

private lemma decay_contradiction {a b d : ℝ} (hd : a < d)
    (hu : 90 * d ≤ b) (hv : b < 90 * a) : False :=
  not_lt_of_ge hu (hv.trans (mul_lt_mul_of_pos_left hd (by norm_num)))

/-- At self-duality even one passing cube is impossible. -/
theorem no_seed (h : System W) (l : ℕ+) :
    1 / 100 < delta (periodic (share Y W)) (cube l) := by
  by_contra! hle
  have hu := ((system _ critical_pos).share h).decay l hle 8
  have hl := uniform h (l*2^8)
  refine decay_contradiction hl hu ?_
  norm_num

theorem wilson (β : ℝ) (l : ℕ+) :
    1 / 100 < delta (periodic (share Y (SU2TwistTrace.boxes (SU2TwistTrace.linear β))))
      (cube l) :=
  no_seed (SU2TwistTrace.system _) _

/-- Averaging any nonnegative shared sector against the Wilson sectors
preserves the upper bound on the loss from inserting a twist. -/
theorem share_loss {A : TwistDichotomy.Boxes} (ha : System A) (h : System W)
    (x : Size) (w : Label) :
    1 - share A W x w / share A W x 0 ≤ 4 * delta (periodic W) x := by
  let c := 1 - 4 * delta (periodic W) x
  have he (v : Label) : c * W x (v+0) ≤ W x (v+w) := by
    by_cases hc : 0 ≤ c
    · have hh := h.lift x (v+w)
      rw [sub_le_comm, le_div_iff₀ (h.pos x)] at hh
      exact (mul_le_mul_of_nonneg_left (h.upper _ _) hc).trans hh
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (h.nonneg _ _)).trans
        (h.nonneg _ _)
  rw [sub_le_comm, le_div_iff₀ ((ha.share h).pos x)]
  unfold share
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact sum_le_sum fun v _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he v) (ha.nonneg x v)

/-- Every twist ratio can converge exponentially in the side, although
the coupled trace fails the defect test at every even side. -/
theorem wilson_loss {β : ℝ} (hβ : 0 ≤ β) (hu : β ≤ 1/307200) (k : ℕ) (w : Label) :
    let Q := share Y (SU2TwistTrace.boxes (SU2TwistTrace.linear β))
    let x := cube (2^k)
    0 ≤ 1 - Q x w / Q x 0 ∧
      90 * (1 - Q x w / Q x 0) ≤ 4 * (9/10)^(2^k) ∧
      1 / 100 < delta (periodic Q) x := by
  let Z := SU2TwistTrace.boxes (SU2TwistTrace.linear β)
  have hz : System Z := SU2TwistTrace.system _
  have hQ := (system _ critical_pos).share hz
  have ht : delta (periodic Z) (cube 1) ≤ 1/100 := by
    have hl : SU2PurityTest.side [] 1 = 2 := by decide
    have hh := SU2PurityTest.delta_bound β [] hβ 1
    rw [hl] at hh
    norm_num at hh
    have hd : delta (periodic Z) (cube 1) = SU2PurityTest.delta β [] 1 := by
      rw [SU2PurityTest.delta_eq,delta,SU2TwistTrace.ordinary]
      rfl
    rw [hd]
    linarith
  have hd := hz.decay _ ht k
  rw [one_mul] at hd
  refine ⟨sub_nonneg.mpr ((div_le_one (hQ.pos _)).mpr (hQ.upper _ _)),?_,wilson _ _⟩
  have hh := share_loss (system _ critical_pos) hz (cube (2^k)) w
  linarith only [hh,hd]

end Mettapedia.QuantumTheory.YangMills.BinaryTorus
