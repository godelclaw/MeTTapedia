import MettapediaFourColor.SixContactCycle

/-! At an unmatched six the two contacts are two steps apart in its link.
The intervening five cannot mediate two consecutive turns of the row. -/
namespace FourColor.SixContactCycle

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open WheelNeighborhood FiveRimSaturation OriginalMatchedWheelColouring
noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rot : Data G) (sph : SphericalSixStarSupply.Sphere G rot)
  (deg : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (P : Row G) (absent : ¬ HasMatchedSix rot) (filled : Filled G)

abbrev Side {n : ℕ} [NeZero n] (i j : Fin n) : Prop := j = i + 1 ∨ i = j + 1

structure Link (G : SimpleGraph V) (x : V) (n : ℕ) [NeZero n] where
  r : Fin n → V
  inj : Function.Injective r
  adj : ∀ i, G.Adj x (r i)
  cover : ∀ v, G.Adj x v → ∃ i, r i = v
  ring : ∀ i j, G.Adj (r i) (r j) ↔ Side i j

include sph deg in
theorem link {n : ℕ} [NeZero n] (d : G.Dart) (arity : G.degree d.fst = n) :
    ∃ L : Link G d.fst n, L.r = neighbor rot d := by
  have pos := NeZero.pos n
  have step (i : Fin n) : next pos i = i+1 := by
    apply Fin.ext
    simp [next,Fin.val_add,Nat.add_mod_mod]
  refine ⟨⟨neighbor rot d,neighbor_injective rot d sph.cyclic arity pos,adjacent rot d,
    fun _ => covers rot d sph.cyclic arity,?_⟩,rfl⟩
  intro i j
  simpa only [step,Side] using rim_adj_iff rot d
    (EulerianDartGeometry.triangular _ (EulerianSphere.ofSimple _ sph))
    sph.cyclic arity pos (fun _ _ _ => NativeFaceCorners.triangle_facial rot sph deg) i j

private theorem path5 : ∀ i j k : Fin 5, Side 0 i → Side i j → Side j k →
    j ≠ 0 → i ≠ k → ¬ Side 0 k ∧
    ∀ t, t ≠ 0 → t ≠ i → t ≠ j → t ≠ k → Side 0 t ∧ Side k t := by decide

include sph deg in
theorem fifth {q a b c d : V} (five : G.degree q = 5)
    (qa : G.Adj q a) (qb : G.Adj q b) (qc : G.Adj q c) (qd : G.Adj q d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (ca : c ≠ a) (bd : b ≠ d) :
    ¬ G.Adj a d ∧ ∃ x, G.Adj q x ∧ G.Adj a x ∧ G.Adj d x ∧
      ∀ t, G.Adj q t → t ≠ a → t ≠ b → t ≠ c → t ≠ d → t = x := by
  let e : G.Dart := ⟨(q,a),qa⟩
  obtain ⟨L,eq⟩ := link rot sph deg e (n := 5) five
  have zero : L.r 0 = a := by rw [eq]; rfl
  obtain ⟨i,rfl⟩ := L.cover b qb
  obtain ⟨j,rfl⟩ := L.cover c qc
  obtain ⟨k,rfl⟩ := L.cover d qd
  rw [← zero] at ab ca ⊢
  have path := path5 i j k ((L.ring _ _).mp ab) ((L.ring _ _).mp bc) ((L.ring _ _).mp cd)
    (fun h => ca (congrArg L.r h)) (fun h => bd (congrArg L.r h))
  have hi : ∃ t : Fin 5, t ∉ ({0,i,j,k} : Finset (Fin 5)) := by
    have small : ({0,i,j,k} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
      have h := Finset.card_insert_le (0 : Fin 5) {i,j,k}
      have h' := Finset.card_insert_le i {j,k}
      have h'' := Finset.card_insert_le j {k}
      simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at h'' ⊢
      omega
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    exact ⟨t,ht⟩
  obtain ⟨t,ht⟩ := hi
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  have two := path.2 t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
  refine ⟨fun h => path.1 ((L.ring _ _).mp h),L.r t,L.adj t,(L.ring _ _).mpr two.1,
    (L.ring _ _).mpr two.2,?_⟩
  intro v hv h0 h1 h2 h3
  obtain ⟨u,rfl⟩ := L.cover v hv
  apply congrArg L.r
  have all : ∀ i j k t u : Fin 5, Side 0 i → Side i j → Side j k →
      j ≠ 0 → i ≠ k → t ∉ ({0,i,j,k} : Finset (Fin 5)) →
      u ∉ ({0,i,j,k} : Finset (Fin 5)) → u = t := by decide
  exact all i j k t u ((L.ring _ _).mp ab) ((L.ring _ _).mp bc) ((L.ring _ _).mp cd)
    (fun h => ca (congrArg L.r h)) (fun h => bd (congrArg L.r h))
    (by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using ht)
    (by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨fun h => h0 (congrArg L.r h),fun h => h1 (congrArg L.r h),
        fun h => h2 (congrArg L.r h),fun h => h3 (congrArg L.r h)⟩)

omit [DecidableEq V] in
theorem Row.back (P : Row G) (i : Fin 6) : G.Adj (P.c i) (P.c (i-1)) := by
  simpa using (P.step (i-1)).symm

omit [DecidableEq V] in
theorem Row.adj_iff (P : Row G) (i j : Fin 6) : G.Adj (P.c i) (P.c j) ↔ Side i j := by
  constructor
  · intro h
    rcases P.only i _ h (P.six j) with a|a
    · right
      rw [P.inj a,sub_add_cancel]
    exact Or.inl (P.inj a)
  rintro (rfl|rfl)
  · exact P.step _
  · exact (P.step _).symm

structure Turn (P : Row G) (i : Fin 6) extends Link G (P.c i) 6 where
  start : r 0 = P.c (i-1)
  stop : r 2 = P.c (i+1)

include sph deg absent in
theorem turn (i : Fin 6) : Nonempty (Turn P i) := by
  let d : G.Dart := ⟨(P.c i,P.c (i-1)),P.back i⟩
  have arity : G.degree d.fst = 6 := P.six i
  obtain ⟨L,eq⟩ := link rot sph deg d arity
  have zero : L.r 0 = P.c (i-1) := by rw [eq]; rfl
  obtain ⟨k,stop⟩ := L.cover _ (P.step i)
  have different : k ≠ 0 := by
    intro same
    have := P.inj (stop.symm.trans (congrArg L.r same |>.trans zero))
    exact (by fin_cases i <;> contradiction : False)
  have apart : ¬ Side 0 k := by
    intro h
    have e := (L.ring 0 k).mpr h
    rw [zero,stop,P.adj_iff] at e
    unfold Side at e
    fin_cases i <;> rcases e with e|e <;> contradiction
  have other (j : Fin 6) (hz : j ≠ 0) (hk : j ≠ k) : G.degree (L.r j) = 5 := by
    apply (deg _).resolve_right
    intro six
    exact (P.only i _ (L.adj j) six).elim
      (fun h => hz (L.inj (h.trans zero.symm))) (fun h => hk (L.inj (h.trans stop.symm)))
  have across : k ≠ 3 := by
    rintro rfl
    apply absent
    refine ⟨d,arity,{1,4},by decide,?_⟩
    intro j
    change G.degree (neighbor rot d j) = _
    rw [← eq]
    have a : G.degree (L.r 0) = 6 := zero.symm ▸ P.six _
    have b : G.degree (L.r 3) = 6 := stop.symm ▸ P.six _
    fin_cases j <;> first | exact a | exact b | exact other _ (by decide) (by decide)
  have choices : k = 2 ∨ k = 4 := by
    fin_cases k <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl
  rcases choices with h|h
  · subst k
    exact ⟨L,zero,stop⟩
  subst k
  let rev : Link G (P.c i) 6 := {
    r := fun j => L.r (-j)
    inj := fun _ _ e => neg_injective (L.inj e)
    adj := fun _ => L.adj _
    cover := fun v h => by
      obtain ⟨j,rfl⟩ := L.cover v h
      exact ⟨-j,by rw [neg_neg]⟩
    ring := fun j k => (L.ring _ _).trans
      ((by decide : ∀ a b : Fin 6, Side (-a) (-b) ↔ Side a b) j k) }
  exact ⟨rev,zero,stop⟩

omit [DecidableEq V] in
theorem Turn.short {P : Row G} {i : Fin 6} (T : Turn P i) {a b : V}
    (na : G.Adj (P.c i) a) (nb : G.Adj (P.c i) b)
    (la : G.Adj (P.c (i - 1)) a) (ab : G.Adj a b) (br : G.Adj b (P.c (i + 1))) : False := by
  obtain ⟨j,rfl⟩ := T.cover _ na
  obtain ⟨k,rfl⟩ := T.cover _ nb
  rw [← T.start,T.ring] at la
  rw [← T.stop,T.ring] at br
  rw [T.ring] at ab
  exact (by decide : ∀ j k : Fin 6, Side 0 j → Side j k → ¬ Side k 2) j k la ab br

omit [DecidableEq V] in
def Row.shift (P : Row G) (s : Fin 6) : Row G where
  c i := P.c (s+i)
  inj := fun _ _ h => add_left_cancel (P.inj h)
  six _ := P.six _
  step i := by rw [← add_assoc]; exact P.step _
  only i v e h := by simpa only [← add_sub_assoc,← add_assoc] using P.only (s+i) v e h

include sph deg absent filled in
theorem no_four {q : V} (five : G.degree q = 5) (qa : G.Adj q (P.c 0))
    (qb : G.Adj q (P.c 1)) (qc : G.Adj q (P.c 2)) (qd : G.Adj q (P.c 3)) : False := by
  have far {i j : Fin 6} (h : ¬ Side i j) : ¬ G.Adj (P.c i) (P.c j) :=
    fun e => h ((P.adj_iff _ _).mp e)
  obtain ⟨_,x,qx,ax,dx,last⟩ := fifth rot sph deg five qa qb qc qd
    (P.step 0) (P.step 1) (P.step 2) (P.inj.ne (by decide)) (P.inj.ne (by decide))
  have small : G.degree x = 5 := by
    apply (deg _).resolve_right
    intro h
    rcases P.only 0 _ ax h with eq|eq <;> rw [eq] at dx <;> exact far (by decide) dx
  have diff (i : Fin 6) : x ≠ P.c i := by
    intro h
    rw [h,P.six] at small
    contradiction
  obtain ⟨A⟩ := turn rot sph deg P absent 0
  obtain ⟨D⟩ := turn rot sph deg P absent 3
  have xf : ¬ G.Adj x (P.c 5) := fun h => A.short ax qa.symm h.symm qx.symm qb
  have xe : ¬ G.Adj x (P.c 4) := fun h => D.short qd.symm dx qc.symm qx h
  obtain ⟨C,h⟩ := pentagon ax.symm (P.step 5).symm (P.step 4).symm (P.step 3).symm dx
    (diff 5) (P.inj.ne (by decide)) (P.inj.ne (by decide)) (diff 4).symm
    (P.inj.ne (by decide)) xf (far (by decide)) (far (by decide))
    (fun e => xe e.symm) (far (by decide))
  obtain ⟨y,_,all⟩ := filled C
  have touch (i) := (show G.Adj y (![x,P.c 0,P.c 5,P.c 4,P.c 3] i) by
    rw [← h i]; exact all i)
  have ya : G.Adj y (P.c 0) := touch 1
  have yd : G.Adj y (P.c 3) := touch 4
  have yx : G.Adj y x := touch 0
  have qy : q ≠ y := by
    rintro rfl
    have qf : G.Adj q (P.c 5) := touch 2
    exact (diff 5).symm (last _ qf (P.inj.ne (by decide)) (P.inj.ne (by decide))
      (P.inj.ne (by decide)) (P.inj.ne (by decide)))
  exact (fifth rot sph deg small ax.symm qx.symm dx.symm yx.symm
    qa.symm qd yd.symm (P.inj.ne (by decide)) qy).1 ya.symm

variable {P : Row G} (T : ∀ i, Turn P i)

omit [DecidableEq V] in
theorem Turn.five {i : Fin 6} (X : Turn P i) (j : Fin 6) (zero : j ≠ 0) (two : j ≠ 2)
    (profile : ∀ v, G.degree v = 5 ∨ G.degree v = 6) : G.degree (X.r j) = 5 := by
  apply (profile _).resolve_right
  intro six
  exact (P.only i _ (X.adj j) six).elim
    (fun h => zero (X.inj (h.trans X.start.symm)))
    (fun h => two (X.inj (h.trans X.stop.symm)))

def shared (i : Fin 6) := (T i).r 1
def tip (i : Fin 6) := (T i).r 4

omit [DecidableEq V] in
theorem left (i : Fin 6) : G.Adj (shared T i) (P.c (i-1)) := by
  rw [← (T i).start]
  exact ((T i).ring 1 0).mpr (by decide)

omit [DecidableEq V] in
theorem right (i : Fin 6) : G.Adj (shared T i) (P.c (i+1)) := by
  rw [← (T i).stop]
  exact ((T i).ring 1 2).mpr (by decide)

include sph deg absent filled in
theorem different (i : Fin 6) : shared T i ≠ shared T (i+1) := by
  intro eq
  apply no_four rot sph deg (P.shift (i-1)) absent filled ((T i).five 1 (by decide) (by decide) deg)
  · simpa only [shared,Row.shift,add_zero] using left T i
  · simpa only [shared,Row.shift,sub_add_cancel] using
      (show G.Adj (shared T i) (P.c i) from ((T i).adj 1).symm)
  · have h : i-1+2 = i+1 := by fin_cases i <;> decide
    simp only [Row.shift,h]
    exact right T i
  · have h : i-1+3 = i+1+1 := by fin_cases i <;> decide
    simp only [Row.shift,h]
    change G.Adj (shared T i) _
    rw [eq]
    exact right T (i+1)

include sph deg absent filled in
theorem flanks (i : Fin 6) :
    (T i).r 3 = shared T (i+1) ∧ (T i).r 5 = shared T (i-1) := by
  have back : G.Adj (shared T (i-1)) (P.c i) := by simpa using right T (i-1)
  have front : G.Adj (shared T (i+1)) (P.c i) := by simpa using left T (i+1)
  constructor
  · obtain ⟨j,h⟩ := (T i).cover _ front.symm
    have e : Side j 2 := ((T i).ring j 2).mp (by rw [h,(T i).stop]; exact ((T _).adj 1).symm)
    have ne : j ≠ 1 := fun eq => different rot sph deg absent filled T i (by subst j; exact h)
    have : j = 3 := by fin_cases j <;> first | contradiction | rfl
    exact this ▸ h
  · obtain ⟨j,h⟩ := (T i).cover _ back.symm
    have e : Side j 0 := ((T i).ring j 0).mp (by rw [h,(T i).start]; exact ((T _).adj 1).symm)
    have ne : j ≠ 1 := by
      intro eq
      subst j
      have deny := different rot sph deg absent filled T (i-1)
      rw [sub_add_cancel] at deny
      exact deny h.symm
    have : j = 5 := by fin_cases j <;> first | contradiction | rfl
    exact this ▸ h

end
end FourColor.SixContactCycle
