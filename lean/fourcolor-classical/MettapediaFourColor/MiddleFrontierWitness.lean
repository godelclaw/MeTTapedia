import MettapediaFourColor.BoundaryFourFanRepair
import MettapediaFourColor.BoundaryEarRepair

/-!
# Joint colouring witnesses through a changing frontier

A shared cup introduces one leaf colour. Four-neighbour boundary insertions
and a final three-neighbour insertion retain an arbitrary property of the
same original whole colouring. The resulting observation is the exact joint
relation, including every hidden old vertex and the new colour.

Affine colour alignment fixes a proper cap triangle and acts on its entire
middle trace by one edge permutation. These constructor laws do not supply
a conserved middle block or a full fan reduction on their own.
-/

namespace FourColor.MiddleFrontierWitness

open Color SimpleGraph KempeBoundarySplit

/-- The new leaf edge is traversed in both directions, with one shared colour. -/
def Cup (P : List Color → Prop) (et : List Color) : Prop :=
  ∃ a t, et = a :: a :: t ∧ a ≠ 0 ∧ P t

def cupGram (fixed : Bool) (w : Chromogram) : Chromogram :=
  if fixed then .skip :: .skip :: w else .push :: .pop0 :: w

private theorem cup_start (a : Color) (t : List Color) (w : Chromogram)
    (nz : a ≠ 0) (matched : matchg [] t w) :
    matchg [] (a :: a :: t) (cupGram (a == c1) w) := by
  cases a <;> simp_all [cupGram,matchg,matchStep]

private theorem cup_answer (fixed : Bool) (w : Chromogram) (et : List Color)
    (matched : matchg [] et (cupGram fixed w)) :
    ∃ a t, et = a :: a :: t ∧ a ≠ 0 ∧ matchg [] t w := by
  cases et with
  | nil => cases fixed <;> simp [cupGram] at matched
  | cons a et => cases et with
    | nil => cases fixed <;> cases a <;> simp [cupGram,matchg,matchStep] at matched
    | cons b t =>
      cases fixed <;> cases a <;> cases b <;>
        simp_all [cupGram,matchg,matchStep]

theorem cup_closed {P : List Color → Prop} (closed : KempeClosed P) :
    KempeClosed (Cup P) := by
  rintro et ⟨a,t,rfl,nz,start⟩
  obtain ⟨perms,w,matched,answers⟩ := closed t start
  refine ⟨?_,cupGram (a == c1) w,cup_start a t w nz matched,?_⟩
  · intro g
    refine ⟨g a,t.map g,rfl,?_,perms g⟩
    intro eq
    exact nz (g.apply_injective (eq.trans g.apply_zero.symm))
  · intro es accepted
    obtain ⟨b,u,rfl,nz,old⟩ := cup_answer _ _ _ accepted
    exact ⟨b,u,rfl,nz,answers _ old⟩

theorem cup_nonempty {P : List Color → Prop} (start : ∃ et, P et) : ∃ et, Cup P et := by
  obtain ⟨et,start⟩ := start
  exact ⟨c1 :: c1 :: et,c1,et,rfl,by decide,start⟩

/-- An observation retains any property of the same complete old colouring. -/
def Observed {V : Type*} (G : SimpleGraph V) (allow : G.Coloring Color → Prop)
    (ports : List V) (et : List Color) : Prop :=
  ∃ k : G.Coloring Color, allow k ∧ et = trace (ports.map k)

private theorem relation : ∀ u v w z fresh : Color,
    u ≠ v → v ≠ w → w ≠ z → fresh ≠ u → fresh ≠ v → fresh ≠ w → fresh ≠ z →
    KempeFourFan.Related (u+fresh) (fresh+z) (u+v) (v+w) (w+z) := by decide +kernel
private theorem lift : ∀ u v w z a b : Color,
    KempeFourFan.Related a b (u+v) (v+w) (w+z) →
      ∃ fresh, fresh ≠ u ∧ fresh ≠ v ∧ fresh ≠ w ∧ fresh ≠ z ∧
        a = u+fresh ∧ b = fresh+z := by decide +kernel
private theorem trace_path (u v w z : Color) (tail : List Color) :
    trace (u::v::w::z::tail) =
      (u+v)::(v+w)::(w+z)::pairmap (·+·) z (tail++[u]) := by
  simp only [trace_cons,List.cons_append,pairmap_cons]

variable {V : Type*} (G : SimpleGraph V) (allow : G.Coloring Color → Prop)
  (u v w z : V) (tail : List V)

@[simp] theorem four_restrict_apply
    (k : (BoundaryFourFanRepair.grow G u v w z).Coloring Color) (x : V) :
    BoundaryFourFanRepair.restrict k x = k (some x) := rfl

@[simp] theorem three_restrict_apply (a b c : V)
    (k : (BoundaryFanRepair.grow G a b c).Coloring Color) (x : V) :
    BoundaryFanRepair.restrict k x = k (some x) := rfl

@[simp] theorem leaf_restrict_apply (q : V)
    (k : (BoundaryEarRepair.ear G q q).Coloring Color) (x : V) :
    BoundaryEarRepair.restrict k x = k (some x) := rfl

@[simp] theorem leaf_restrict_function (q : V)
    (k : (BoundaryEarRepair.ear G q q).Coloring Color) :
    (BoundaryEarRepair.restrict k : V → Color) = fun x => k (some x) := rfl

/-- The original witness property survives the actual graph constructor. -/
theorem four_exact (uv : G.Adj u v) (vw : G.Adj v w) (wz : G.Adj w z)
    (et : List Color) :
    Observed (BoundaryFourFanRepair.grow G u v w z)
      (fun k => allow (BoundaryFourFanRepair.restrict k))
      (BoundaryFourFanRepair.newPorts u z tail) et ↔
    KempeFourFan.Fan (Observed G allow (BoundaryFourFanRepair.oldPorts u v w z tail)) et := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    let rest := pairmap (·+·) (k (some z))
      ((tail.map fun x => k (some x))++[k (some u)])
    refine ⟨k (some u)+k none,k none+k (some z),k (some u)+k (some v),
      k (some v)+k (some w),k (some w)+k (some z),rest,?_,?_,
      BoundaryFourFanRepair.restrict k,hk,?_⟩
    · simp only [BoundaryFourFanRepair.newPorts,List.map_cons,List.map_map,
        trace_cons,List.cons_append,pairmap_cons]
      rfl
    · exact relation _ _ _ _ _ (k.valid uv) (k.valid vw) (k.valid wz)
        (k.valid (show (BoundaryFourFanRepair.grow G u v w z).Adj none (some u)
          from Or.inl rfl))
        (k.valid (show (BoundaryFourFanRepair.grow G u v w z).Adj none (some v)
          from Or.inr (Or.inl rfl)))
        (k.valid (show (BoundaryFourFanRepair.grow G u v w z).Adj none (some w)
          from Or.inr (Or.inr (Or.inl rfl))))
        (k.valid (show (BoundaryFourFanRepair.grow G u v w z).Adj none (some z)
          from Or.inr (Or.inr (Or.inr rfl))))
    · simp only [BoundaryFourFanRepair.oldPorts,List.map_cons,trace_path]
      rfl
  · rintro ⟨a,b,c,d,e,rest,rfl,rel,k,hk,word⟩
    have data : c=k u+k v ∧ d=k v+k w ∧ e=k w+k z ∧
        rest=pairmap (·+·) (k z) ((tail.map k)++[k u]) := by
      simpa only [BoundaryFourFanRepair.oldPorts,List.map_cons,trace_path,
        List.cons.injEq] using word
    obtain ⟨rfl,rfl,rfl,rfl⟩ := data
    obtain ⟨fresh,hu,hv,hw,hz,rfl,rfl⟩ := lift _ _ _ _ _ _ rel
    refine ⟨BoundaryFourFanRepair.extend k fresh hu hv hw hz,?_,?_⟩
    · have same : BoundaryFourFanRepair.restrict
          (BoundaryFourFanRepair.extend k fresh hu hv hw hz) = k := by
        ext x
        rfl
      change allow (BoundaryFourFanRepair.restrict
        (BoundaryFourFanRepair.extend k fresh hu hv hw hz))
      rw [same]
      exact hk
    · simp only [BoundaryFourFanRepair.newPorts,List.map_cons,List.map_map,
        trace_cons,List.cons_append,pairmap_cons]
      rfl

theorem four_closed (uv : G.Adj u v) (vw : G.Adj v w) (wz : G.Adj w z)
    (closed : KempeClosed (Observed G allow (BoundaryFourFanRepair.oldPorts u v w z tail))) :
    KempeClosed (Observed (BoundaryFourFanRepair.grow G u v w z)
      (fun k => allow (BoundaryFourFanRepair.restrict k))
      (BoundaryFourFanRepair.newPorts u z tail)) := by
  have same := funext fun et => propext (four_exact G allow u v w z tail uv vw wz et)
  rw [same]
  exact KempeFourFan.closed closed

/-- Insertion may change the whole field, but retains the original property. -/
theorem four_nonempty
    (closed : KempeClosed (Observed G allow (BoundaryFourFanRepair.oldPorts u v w z tail)))
    (initial : ∃ C : G.Coloring Color, allow C) :
    ∃ D : (BoundaryFourFanRepair.grow G u v w z).Coloring Color,
      allow (BoundaryFourFanRepair.restrict D) := by
  obtain ⟨C,hC⟩ := initial
  let es := trace ((BoundaryFourFanRepair.oldPorts u v w z tail).map C)
  have size : es.length = tail.length+4 := by simp [es,BoundaryFourFanRepair.oldPorts]
  obtain ⟨word,hw⟩ : ∃ word : Fin (tail.length+4) → Color, List.ofFn word = es := by
    rw [← size]
    exact ⟨es.get,List.ofFn_get es⟩
  have start : Observed G allow (BoundaryFourFanRepair.oldPorts u v w z tail)
      (List.ofFn word) := ⟨C,hC,hw⟩
  obtain ⟨_,gram,matched,_⟩ := closed _ start
  have nz : ∀ i, word i ≠ 0 := by
    intro i hi
    exact matchg_notMem_zero _ [] _ matched (List.mem_ofFn.mpr ⟨i,hi⟩)
  obtain ⟨d,⟨D,hD,hd⟩,ready⟩ := KempeFourFan.prepare closed word nz start
  have h0 : d 0 = D u+D v := by
    simpa [List.ofFn_succ,BoundaryFourFanRepair.oldPorts,trace_path] using
      congrArg (fun l : List Color => l.headD 0) hd
  have h1 : d 1 = D v+D w := by
    simpa [List.ofFn_succ,BoundaryFourFanRepair.oldPorts,trace_path] using
      congrArg (fun l : List Color => l.tail.headD 0) hd
  have h2 : d 2 = D w+D z := by
    simpa [List.ofFn_succ,BoundaryFourFanRepair.oldPorts,trace_path] using
      congrArg (fun l : List Color => l.tail.tail.headD 0) hd
  rw [h0,h1,h2] at ready
  have fresh : ∀ a b c d : Color, KempeFourFan.Ready (a+b) (b+c) (c+d) →
      ∃ f, f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d := by decide +kernel
  obtain ⟨f,hu,hv,hw,hz⟩ := fresh _ _ _ _ ready
  refine ⟨BoundaryFourFanRepair.extend D f hu hv hw hz,?_⟩
  have same : BoundaryFourFanRepair.restrict
      (BoundaryFourFanRepair.extend D f hu hv hw hz) = D := by ext x; rfl
  rw [same]
  exact hD

theorem three_nonempty (a b c : V) (initial : ∃ C : G.Coloring Color, allow C) :
    ∃ D : (BoundaryFanRepair.grow G a b c).Coloring Color,
      allow (BoundaryFanRepair.restrict D) := by
  obtain ⟨C,hC⟩ := initial
  have fresh : ∀ x y z : Color, ∃ f : Color, f ≠ x ∧ f ≠ y ∧ f ≠ z := by decide +kernel
  obtain ⟨f,ha,hb,hc⟩ := fresh (C a) (C b) (C c)
  refine ⟨BoundaryFanRepair.extend C f ha hb hc,?_⟩
  have same : BoundaryFanRepair.restrict (BoundaryFanRepair.extend C f ha hb hc) = C := by
    ext x
    rfl
  rw [same]
  exact hC

private theorem leaf_trace (a b : Color) (t : List Color) :
    trace (a :: b :: a :: t) = (a+b) :: (a+b) :: trace (a :: t) := by
  simp only [trace_cons,List.cons_append,pairmap_cons,add_comm b a]

theorem leaf_exact (q : V) (et : List Color) :
    Observed (BoundaryEarRepair.ear G q q)
      (fun k => allow (BoundaryEarRepair.restrict k))
      (BoundaryEarRepair.ports q q tail) et ↔
    Cup (Observed G allow (q :: tail)) et := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    refine ⟨k (some q)+k none,trace ((q :: tail).map (BoundaryEarRepair.restrict k)),
      ?_,?_,BoundaryEarRepair.restrict k,hk,rfl⟩
    · simp only [BoundaryEarRepair.ports,List.map_cons,List.map_map,Function.comp_def]
      rw [leaf_trace]
      rfl
    · intro zero
      exact k.valid (show (BoundaryEarRepair.ear G q q).Adj (some q) none
        from Or.inl rfl) (Color.add_eq_zero_iff.mp zero)
  · rintro ⟨a,t,rfl,nz,k,hk,word⟩
    have ne : a+k q ≠ k q := by
      intro same
      exact nz (add_right_cancel (same.trans (zero_add _).symm))
    let D := BoundaryEarRepair.extend (u := q) (v := q) k (a+k q) ne ne
    refine ⟨D,?_,?_⟩
    · change allow (BoundaryEarRepair.restrict D)
      simpa only [D,BoundaryEarRepair.restrict_extend] using hk
    · simp only [BoundaryEarRepair.ports,List.map_cons,List.map_map,Function.comp_def]
      change a :: a :: t = trace (k q :: (a+k q) :: k q :: tail.map k)
      have cancel (x y : Color) : x+(y+x)=y := by cases x <;> cases y <;> rfl
      rw [leaf_trace,cancel]
      exact congrArg (fun es => a :: a :: es) word

theorem leaf_closed (q : V)
    (closed : KempeClosed (Observed G allow (q :: tail))) :
    KempeClosed (Observed (BoundaryEarRepair.ear G q q)
      (fun k => allow (BoundaryEarRepair.restrict k))
      (BoundaryEarRepair.ports q q tail)) := by
  have same := funext fun et => propext (leaf_exact G allow tail q et)
  rw [same]
  exact cup_closed closed

theorem rotated_closed (ports : List V)
    (closed : KempeClosed (Observed G allow ports)) :
    KempeClosed (Observed G allow (ports.rotate 1)) := by
  have same : Observed G allow (ports.rotate 1) = Rotated (Observed G allow ports) := by
    funext et
    apply propext
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨trace (ports.map k),by rw [List.map_rotate,trace_rotate],k,hk,rfl⟩
    · rintro ⟨es,rfl,k,hk,rfl⟩
      exact ⟨k,hk,by rw [List.map_rotate,trace_rotate]⟩
  rw [same]
  exact closed_rotated closed

/-- A proper cap triangle determines an affine relabelling of its whole field. -/
theorem align_triangle : ∀ q h s Q H S : Color,
    q ≠ h → q ≠ s → h ≠ s → Q ≠ H → Q ≠ S → H ≠ S →
      ∃ g : EdgePerm, g (h+q) = H+Q ∧ g (s+q) = S+Q := by decide +kernel

def affine (g : EdgePerm) (q Q x : Color) : Color := Q + g (q+x)

theorem affine_injective (g : EdgePerm) (q Q : Color) :
    Function.Injective (affine g q Q) := by
  intro x y equal
  exact add_left_cancel (g.apply_injective (add_left_cancel equal))

theorem affine_triangle (g : EdgePerm) (q h s Q H S : Color)
    (one : g (h + q) = H + Q) (two : g (s + q) = S + Q) :
    affine g q Q q = Q ∧ affine g q Q h = H ∧ affine g q Q s = S := by
  have cancel (a b : Color) : a + (b+a) = b := by cases a <;> cases b <;> rfl
  refine ⟨?_,?_,?_⟩
  · simp [affine]
  · unfold affine
    rw [add_comm q h,one]
    exact cancel Q H
  · unfold affine
    rw [add_comm q s,two]
    exact cancel Q S

theorem affine_trace (g : EdgePerm) (q Q : Color) (cs : List Color) :
    trace (cs.map (affine g q Q)) = (trace cs).map g := by
  have exact_map : cs.map (affine g q Q) =
      ((cs.map (fun c => q+c)).map g).map (fun c => Q+c) := by
    simp only [List.map_map,Function.comp_def]
    rfl
  rw [exact_map,trace_map_add,trace_map,trace_map_add]

end FourColor.MiddleFrontierWitness
