import MettapediaFourColor.AngleCircleTurn

/-!
# Index opposite words by the degrees at the ends and the two common corners
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Port Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Station Ternary EvenWheelBoundaryReading
set_option backward.isDefEq.respectTransparency false

def prev (a : ℕ) :=
  let d := size a
  let p := number a
  let q := 8^(d-1)
  d + 16*(p%q*8+p/q)

theorem bound_pack {f : ℤ → ℕ} (a : ∀ i, Tag (f i)) (d : ℕ) : pack f d < 8^d := by
  induction d generalizing f with
  | zero => simp [pack]
  | succ d ih =>
    rw [pack,pow_succ]
    have := small a 0
    specialize ih (shift a)
    omega

theorem prev_code {x : Word} (ok : Regular x) : prev (encode x) = encode (turnWord.symm x) := by
  have v := ok.period (-1)
  have lo := ok.lower
  simp only [prev,size_code ok,number_code ok]
  change x.1 + 16 * _ = x.1 + 16 * pack (fun i => x.2 (i-1)) x.1
  let d := x.1 - 1
  have e : x.1 = d+1 := by unfold d;omega
  have last : x.2 d = x.2 (-1) := by
    exact (congrArg x.2 (show (d:ℤ) = -1 + (x.1:ℤ) by omega)).trans v
  have b := bound_pack ok.letters d
  rw [e,Nat.add_sub_cancel,append,last]
  let a := pack x.2 d
  have rem : (a + x.2 (-1) * 8^d) % 8^d = a :=
    by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b]
  have div : (a + x.2 (-1) * 8^d) / 8^d = x.2 (-1) :=
    by rw [Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt b,zero_add]
  rw [rem,div,pack]
  simp only [add_sub_cancel_right,zero_sub]
  rw [mul_comm _ 8,add_comm _ (x.2 _)]

abbrev Key := ℕ × ℕ × ℕ × ℕ

def key (a : ℕ) : Key :=
  let x := decode a
  (min x.1 7,x.2 0,x.2 (-1),x.2 1)

def flip (k : Key) : Key := (k.2.1,k.1,k.2.2.2,k.2.2.1)

def sectionFor (k : Key) := labels.filter fun x => key x == k

def keys : List Key := [5,6,7].flatMap fun a => [5,6,7].flatMap fun b =>
    [5,6,7].flatMap fun c => [5,6,7].map fun d => (a,b,c,d)

def both (x y : ℕ) := endTest (decode x) (decode y) && endTest (decode y) (decode x)

def edges (k : Key) :=
  let l := sectionFor k
  let r := sectionFor (flip k)
  l.map fun x => (x,r.filter (both x))

def starts := keys.flatMap edges

private theorem among {a : ℕ} (h : Tag a) : a ∈ [5,6,7] :=
  by simpa [Tag] using h

theorem valid_key {x : Word} (ok : Regular x) : key (encode x) ∈ keys := by
  simp only [key,decode_code ok]
  have := ok.lower
  have r : Tag (min x.1 7) := by unfold Tag;omega
  exact List.mem_flatMap.mpr ⟨_,among r, List.mem_flatMap.mpr ⟨_,among (ok.letters 0),
    List.mem_flatMap.mpr ⟨_,among (ok.letters (-1)),
      List.mem_map.mpr ⟨_,among (ok.letters 1),rfl⟩⟩⟩⟩

theorem initial {x y : Word} (p : Around x) (q : Around y) (h : Compatible x y) :
    ∃ row, (encode x,row) ∈ starts ∧ encode y ∈ row := by
  have a := regular p.here
  have b := regular q.here
  have k : key (encode y) = flip (key (encode x)) := by
    simp only [key,flip,decode_code a,decode_code b]
    exact Prod.ext h.1.2.1.symm (Prod.ext h.2.2.1 (Prod.ext h.1.2.2.1.symm h.2.2.2.1))
  have ok : both (encode x) (encode y) := by
    rw [both,decode_code a,decode_code b]
    exact Bool.and_eq_true_iff.mpr ⟨(endTest_iff p.here).mpr h.1,(endTest_iff q.here).mpr h.2⟩
  refine ⟨_,List.mem_flatMap.mpr ⟨_,valid_key a,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨mem_labels p,by simp⟩,rfl⟩⟩,?_⟩
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_labels q,beq_iff_eq.mpr k⟩,ok⟩

end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Circle
