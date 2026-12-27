import MettapediaFourColor.LocalPortPipeColour

/-!
# The shortest possible change at these arms

When four or fewer edges change, the only possible route to a port
would be the four-edge detour around the marked pentagonal face.
The arm colours rule it out.
-/
namespace FourColor.Augment.Local.Port.Pipe
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {f g : Field n} {a b c d u v : Ink}

theorem bit_zero (x y : Ink) : bit x y = 0 ↔ x = y := by simp [bit]

theorem Fork.costs (x : Fork a b c) (y : Fork d u v) :
    bit b u ≤ bit c v + bit a d ∧ bit c v ≤ bit b u + bit a d ∧
      bit a d ≤ bit b u + bit c v := by
  have t : Fork b c a := ⟨x.back,x.next,x.live,by rw [← add_assoc,add_comm]; exact x.sum⟩
  have r : Fork u v d := ⟨y.back,y.next,y.live,by rw [← add_assoc,add_comm]; exact y.sum⟩
  have l : Fork c b a := ⟨x.next,x.back,x.live,by rw [← add_assoc,add_comm,add_comm c]; exact x.sum⟩
  have k : Fork v u d := ⟨y.next,y.back,y.live,by rw [← add_assoc,add_comm,add_comm v]; exact y.sum⟩
  exact ⟨t.cost r,l.cost k,x.cost y⟩

theorem Fork.same (x : Fork a b c) (y : Fork d u v) (e : a = d) : bit b u = bit c v := by
  obtain ⟨h,i,_⟩ := x.costs y
  rw [(bit_zero _ _).mpr e] at h i
  omega

theorem budget (pos : 1 ≤ n) (hf : Legal f) (hg : Legal g) (small : cost f g ≤ 4) :
    f.wire 0 = g.wire 0 ∨ f.pent = g.pent ∧ f.turn = g.turn := by
  by_cases e : f.wire 0 = g.wire 0
  · exact .inl e
  obtain ⟨_,_,u,v,w⟩ := two_changes ((hf.parity 0).trans (hg.parity 0).symm) e
  have t := apart u v w
  have p := Finset.single_le_sum (f := fun j => dist (f.wire j) (g.wire j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  let i : Fin n := ⟨0,pos⟩
  have q := Finset.single_le_sum (f := fun j =>
    dist (f.right j) (g.right j) + dist (f.left j) (g.left j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have r : 2 ≤ _ := (show 2 ≤ dist (f.wire i.castSucc) (g.wire i.castSucc)
    from t).trans ((hf.charge hg i).trans q)
  unfold cost at small
  right
  constructor
  · funext j
    by_contra m
    have := point j m
    omega
  funext j
  by_contra m
  have := point j m
  omega

/-- Count the changes from the two ends of the five-cycle, in parallel
with those on the five blocks between the four spokes of the 11-cycle. -/
theorem short_route {p q r s t i j k l x y z w v : ℕ}
    (small : p + q + r + s + t + (i + j + k + l) + (2 * x + 2 * y + 2 * z + 2 * w + 3 * v) ≤ 4)
    (pa : p ≤ q + i ∧ q ≤ p + i ∧ i ≤ p + q)
    (pb : q ≤ r + j ∧ r ≤ q + j ∧ j ≤ q + r)
    (pc : r ≤ s + k ∧ s ≤ r + k ∧ k ≤ r + s)
    (pd : s ≤ t + l ∧ t ≤ s + l ∧ l ≤ s + t)
    (ta : x ≤ y + i ∧ y ≤ x + i ∧ i ≤ x + y)
    (tb : y ≤ z + j ∧ z ≤ y + j ∧ j ≤ y + z)
    (tc : z ≤ w + k ∧ w ≤ z + k ∧ k ≤ z + w)
    (td : w ≤ v + l ∧ v ≤ w + l ∧ l ≤ w + v)
    (hit : 0 < p ∨ 0 < t ∨ 0 < x ∨ 0 < v) :
    0 < p ∧ 0 < i ∧ 0 < x ∧ q = 0 ∧ y = 0 ∧ v = 0 ∧ t = 0 := by
  have spoke : 0 < i + j + k + l := by
    by_contra! h
    obtain ⟨rfl,rfl,rfl,rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by
      clear * - h
      omega
    simp only [add_zero] at pa pb pc pd ta tb tc td small
    have a := le_antisymm pa.1 pa.2.1
    have b := le_antisymm pb.1 pb.2.1
    have c := le_antisymm pc.1 pc.2.1
    have d := le_antisymm pd.1 pd.2.1
    have e := le_antisymm ta.1 ta.2.1
    have f := le_antisymm tb.1 tb.2.1
    have g := le_antisymm tc.1 tc.2.1
    have m := le_antisymm td.1 td.2.1
    rw [a,b,c,d,e,f,g,m] at small
    rw [a,b,c,d,e,f,g,m] at hit
    clear * - small hit
    omega
  have two {a b c d e : ℕ} (u : i ≤ a + b) (v : j ≤ b + c) (w : k ≤ c + d) (x : l ≤ d + e) :
      0 < a + b + c + d + e := by
    clear * - u v w x spoke
    omega
  have bottom := two pa.2.2 pb.2.2 pc.2.2 pd.2.2
  have top := two ta.2.2 tb.2.2 tc.2.2 td.2.2
  have limits : p + q + r + s + t = 1 ∧ i + j + k + l = 1 ∧ x + y + z + w = 1 ∧ v = 0 := by
    clear * - bottom spoke top small
    omega
  obtain ⟨bt,sp,tp,rfl⟩ := limits
  clear small bottom top spoke
  by_cases ht : 0 < t
  · have l1 : l = 1 := by have := pd.2.1; clear * - ht bt sp this; omega
    have w1 : w = 1 := by have := td.2.2; clear * - tp l1 this; omega
    have := tc.2.1
    clear * - sp tp l1 w1 this
    omega
  have ip : 0 < i := by
    have f := pa.1
    have b := ta.1
    clear * - bt tp ht f b hit
    omega
  have xx := ta.2.2
  have pp := pa.2.2
  have b := tb.1
  have c := pb.1
  clear * - sp bt tp ip xx pp b c
  omega

end
end FourColor.Augment.Local.Port.Pipe
