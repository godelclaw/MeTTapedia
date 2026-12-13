import MettapediaFourColor.FiveCylinderMinimum

/-!
# The boundary shift is forced

Read three successive rows a,b,c. If both outer rows omit d, the
middle row determines both of them. In particular c is the one-place
shift of a. No restriction is imposed on the number of d's in b.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

abbrev Colour := Fin 4

def shift (a : Word) : Word := fun i => a (i+1)

theorem fourth (d x y u v : Colour) (dx : d ≠ x) (dy : d ≠ y) (xy : x ≠ y)
    (du : d ≠ u) (xu : x ≠ u) (yu : y ≠ u)
    (dv : d ≠ v) (xv : x ≠ v) (yv : y ≠ v) : u = v := by
  unfold Colour at *
  omega

/-- Two unequal anchors on a three-coloured rim determine a two-vertex
gap when both missing vertices also avoid m. -/
private theorem gap (d m x y u v s t : Colour) (dm : d ≠ m)
    (dx : d ≠ x) (dy : d ≠ y) (xy : x ≠ y)
    (du : d ≠ u) (dv : d ≠ v) (ds : d ≠ s) (dt : d ≠ t)
    (mu : m ≠ u) (mv : m ≠ v) (ms : m ≠ s) (mt : m ≠ t)
    (xu : x ≠ u) (xs : x ≠ s) (yv : y ≠ v) (yt : y ≠ t)
    (uv : u ≠ v) (st : s ≠ t) : u = s ∧ v = t := by
  by_cases mx : m = x
  · have eq := fourth d m y v t dm dy (mx ▸ xy) dv mv yv dt mt yt
    exact ⟨fourth d m v u s dm dv mv du mu uv.symm ds ms (eq ▸ st.symm),eq⟩
  have eq := fourth d m x u s dm dx mx du mu xu ds ms xs
  exact ⟨eq,fourth d m u v t dm du mu dv mv uv dt mt (eq ▸ st)⟩

private theorem adjacent {b : Word} (r : rim b) (d : Colour) :
    ∃ i, d ≠ b i ∧ d ≠ b (i+1) := by
  by_contra! empty
  have every (i : Column) : b i = d ↔ b (i+1) ≠ d :=
    ⟨fun e h => r i (e.trans h.symm),fun h => by
      by_contra off
      exact h (empty i (Ne.symm off)).symm⟩
  have step (i : Column) : b i = d ↔ b (i+1+1) = d := by
    rw [every i,ne_eq,every (i+1),not_ne_iff]
  have same : b 0 = d ↔ b 4 = d := (step 0).trans (step 2)
  exact iff_not_self (same.trans (every 4))

/-- The two consecutive middle entries off d decide three outer entries.
The remaining two are determined either from both sides or by the gap law. -/
theorem incoming_unique {a b z : Word} {d : Colour}
    (ab : joins a b) (zb : joins z b) (da : cap d a) (dz : cap d z) : a = z := by
  obtain ⟨j,l,r⟩ := adjacent ab.2.1 d
  let i := j+1
  let p := i+1
  let q := p+1
  let t := q+1
  have wrap : t+1 = j := by change j+1+1+1+1+1 = j; fin_cases j <;> rfl
  have eq (k : Column) (off : d ≠ b k) :
      a k = z k ↔ a (k+1) = z (k+1) := by
    constructor
    · intro e
      exact fourth d (b k) (a k) _ _ off (da _) (ab.2.2 k).1
        (da _) (ab.2.2 k).2 (ab.1 k) (dz _) (zb.2.2 k).2 (e ▸ zb.1 k)
    · intro e
      exact fourth d (b k) (a (k+1)) _ _ off (da _) (ab.2.2 k).2
        (da _) (ab.2.2 k).1 (ab.1 k).symm (dz _) (zb.2.2 k).1 (e ▸ (zb.1 k).symm)
  have mid : a i = z i := fourth d (b j) (b i) _ _ l r (ab.2.1 j)
    (da _) (ab.2.2 j).2 (ab.2.2 i).1 (dz _) (zb.2.2 j).2 (zb.2.2 i).1
  have left := (eq j l).mpr mid
  have right : a p = z p := (eq i r).mp mid
  have distinct : a p ≠ a j := by
    have e : a j = b i := fourth d (b j) (a i) _ _ l (da _) (ab.2.2 j).2
      (da _) (ab.2.2 j).1 (ab.1 j).symm r (ab.2.1 j) (ab.2.2 i).1.symm
    rw [e]
    exact (ab.2.2 i).2.symm
  have rest : a q = z q ∧ a t = z t := by
    by_cases hit : d = b q
    · have h := (eq t (hit.symm ▸ ab.2.1 q)).mpr (by rw [wrap,left])
      exact ⟨(eq p (hit.symm ▸ (ab.2.1 p).symm)).mp right,h⟩
    have x : a p ≠ z q := by rw [right]; exact zb.1 p
    have y : a j ≠ a t := by simpa only [wrap] using (ab.1 t).symm
    have w : a j ≠ z t := by rw [left]; simpa only [wrap] using (zb.1 t).symm
    exact gap d (b q) (a p) (a j) _ _ _ _ hit (da _) (da _) distinct
      (da _) (da _) (dz _) (dz _) (ab.2.2 q).1 (ab.2.2 q).2
      (zb.2.2 q).1 (zb.2.2 q).2 (ab.1 p) x y w (ab.1 q) (zb.1 q)
  funext k
  have cases : ∀ j k : Column,
      k = j ∨ k = j+1 ∨ k = j+1+1 ∨ k = j+1+1+1 ∨ k = j+1+1+1+1 := by decide +kernel
  rcases cases j k with e|e|e|e|e <;> rw [e]
  · exact left
  · exact mid
  · exact right
  · exact rest.1
  · exact rest.2

theorem forced {a b c : Word} {d : Colour} (ab : joins a b) (bc : joins b c)
    (da : cap d a) (dc : cap d c) : c = shift a := by
  let prev : Word := fun i => c (i-1)
  have back : joins prev b := by
    refine ⟨fun i => ?_,bc.1,fun i => ⟨?_,?_⟩⟩
    · simpa only [prev,add_sub_cancel_right,sub_add_cancel] using bc.2.1 (i-1)
    · simpa only [prev,sub_add_cancel] using (bc.2.2 (i-1)).2.symm
    · simpa only [prev,add_sub_cancel_right] using (bc.2.2 i).1.symm
  have same := incoming_unique back ab (fun i => dc (i-1)) da
  funext i
  simpa only [prev,add_sub_cancel_right,shift] using congrFun same (i+1)

end FourColor.FiveRingReturn
