import MettapediaFourColor.HingeDegrees
import MettapediaFourColor.TriangularFlipSimplicity

/-!
# Realizing the simultaneous dart formula by native spherical flips

The untouched faces are the induction invariant. Distinct sites have
disjoint face sets even when their vertex sets overlap. A new diagonal
spans two rows, so no original or earlier edge can duplicate it.
-/
namespace FourColor.HingeCylinder

open CylinderDarts Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {k n : ℕ}

def owns (s : Site k n) (d : D k n) : Prop :=
  d.2 = s.2 ∧ (d.1.1 = .inr (false,s.1.succ) ∨ d.1.1 = .inr (true,s.1.castSucc))

theorem owner {s t : Site k n} {d : D k n} (hs : owns s d) (ht : owns t d) : s = t := by
  obtain ⟨i,h⟩ := hs
  obtain ⟨j,g⟩ := ht
  apply Prod.ext _ (i.symm.trans j)
  rcases h with h|h <;> rcases g with g|g <;> simpa [Fin.ext_iff] using h.symm.trans g

theorem mine (s : Site k n) (b : Bool) : owns s (slot s b) := by
  cases b <;> simp [owns,slot]

theorem untouched (A : Finset (Site k n)) (s : Site k n) (missing : s ∉ A)
    {d : D k n} (hd : owns s d) :
    origin (· ∈ A) d = source k (rot n) d := by
  apply (fixed _ _).1
  rintro ⟨⟨t,b⟩,ht,h⟩
  have same : s = t := owner hd (h ▸ mine t b)
  exact missing (same.symm ▸ ht)

theorem no_original (s : Site k n) (d : D k n)
    (u : source k (rot n) d = tip s true)
    (v : source k (rot n) (CylinderDarts.flip k (rot n) d) = tip s false) : False := by
  rw [reverse_source_target] at v
  rcases d with ⟨⟨kind,p⟩,i⟩
  rcases kind with cap | ⟨side,r⟩
  · cases cap <;> fin_cases p <;>
      simp [source,face,tip,Fin.ext_iff] at u v; omega
  · cases side <;> fin_cases p <;>
      simp [source,face,tip,upper,lower,Fin.ext_iff] at u v <;> omega

theorem fresh (A : Finset (Site k n)) (s : Site k n) (missing : s ∉ A) (d : D k n)
    (u : origin (· ∈ A) d = tip s true)
    (v : origin (· ∈ A) (CylinderDarts.flip k (rot n) d) = tip s false) : False := by
  by_cases h : ∃ a, changed (· ∈ A) d a
  · obtain ⟨⟨t,b⟩,ht,rfl⟩ := h
    change origin _ (slot t b) = _ at u
    change origin _ (CylinderDarts.flip _ _ (slot t b)) = _ at v
    rw [moved _ t b ht] at u
    rw [reverse,moved _ t _ ht] at v
    cases b
    · simp [tip,Fin.ext_iff] at u v
      omega
    · have eq : t = s := by simpa [tip,Prod.ext_iff,Fin.ext_iff] using u
      exact missing (eq ▸ (show t ∈ A from ht))
  · rw [(fixed _ h).1] at u
    rw [(fixed _ h).2] at v
    exact no_original s d u v

abbrev Edges (k n : ℕ) := (raw k (rot n) 0 (FiniteAntiprism.no_fixed n)).Edge
abbrev Map (k n : ℕ) := RotationSystem.{0,0,0} (V k n) (Edges k n)

structure Realized (A : Finset (Site k n)) (R : Map k n) (e : D k n ≃ R.D) : Prop where
  sphere : EulerianSphere.Geometry R
  simple : NativeSimpleCore.Simple R
  src : ∀ d, R.vertOf (e d) = origin (· ∈ A) d
  rev : ∀ d, R.alpha (e d) = e (CylinderDarts.flip k (rot n) d)
  face : ∀ d, (∀ s ∈ A, ¬owns s d) → R.phi (e d) = e (CylinderDarts.face k d)

theorem start : Realized (∅ : Finset (Site k n)) (CylinderHeawood.sphere k n) (Equiv.refl _) := by
  refine ⟨geometry k _ 0 (FiniteAntiprism.no_fixed n) (FiniteAntiprism.cyclic n),
    ?_,?_,fun _ => rfl,fun d _ => native_face _ _ _ _ d⟩
  · intro x y a b
    exact source_pair_injective k (rot n) (FiniteAntiprism.no_fixed n)
      (FiniteAntiprism.no_two n) (Prod.ext a b)
  · intro d
    exact (fixed (· ∈ (∅ : Finset (Site k n))) (d := d) (by simp [changed])).1.symm

variable {A : Finset (Site k n)} {R : Map k n} {e : D k n ≃ R.D}
  (h : Realized A R e) (s : Site k n) (hs : s ∉ A)

include h hs in
theorem live {d : D k n} (hd : owns s d) :
    R.phi (e d) = e (face k d) :=
  h.face d fun _ ht own => hs ((owner own hd) ▸ ht)

include h hs in
theorem ends :
    TriangularFlip.corner R (e (slot s false)) =
      ![source k (rot n) (slot s false),source k (rot n) (slot s true),tip s true,tip s false] := by
  have p (b) := live h s hs (mine s b)
  have q (b) := live h s hs (d := face k (slot s b)) (mine s b)
  have a (b) := untouched A s hs (mine s b)
  have u (b) := untouched A s hs (d := face k (face k (slot s b))) (mine s b)
  unfold TriangularFlip.corner
  rw [h.rev,reverse,Bool.not_false,p,p,q,q,h.src,h.src,h.src,h.src,a,a,u,u,corner,corner]
  rfl

include h hs in
theorem distinct : Function.Injective (TriangularFlip.corner R (e (slot s false))) := by
  rw [ends h s hs]
  have ne := FiniteAntiprism.no_fixed n s.2
  change rot n s.2 ≠ s.2 at ne
  intro i j eq
  fin_cases i <;> fin_cases j <;>
    simp [slot,source,tip,upper,lower,ne,Ne.symm ne,Fin.ext_iff] at eq ⊢

include h hs in
theorem within (i : Fin 6) :
    ∃ d, owns s d ∧ e d = TriangularFlip.chart R (e (slot s false)) i := by
  have p (b) := live h s hs (mine s b)
  have q (b) := live h s hs (d := face k (slot s b)) (mine s b)
  unfold TriangularFlip.chart
  rw [h.rev,reverse,Bool.not_false,p,p,q,q]
  fin_cases i
  · exact ⟨_,mine s false,rfl⟩
  · exact ⟨face k (slot s false),mine s false,rfl⟩
  · exact ⟨face k (face k (slot s false)),mine s false,rfl⟩
  · exact ⟨_,mine s true,rfl⟩
  · exact ⟨face k (slot s true),mine s true,rfl⟩
  · exact ⟨face k (face k (slot s true)),mine s true,rfl⟩

def exchange (s : Site k n) := Equiv.swap (slot s false) (slot s true)

theorem exchange_away {d : D k n} (hd : ¬owns s d) : exchange s d = d :=
  Equiv.swap_apply_of_ne_of_ne (fun eq => hd (eq ▸ mine s false))
    (fun eq => hd (eq ▸ mine s true))

theorem exchange_rev (d : D k n) :
    CylinderDarts.flip k (rot n) (exchange s d) =
      exchange s (CylinderDarts.flip k (rot n) d) := by
  by_cases a : d = slot s false
  · subst d
    simp [exchange,reverse]
  by_cases b : d = slot s true
  · subst d
    simp [exchange,reverse]
  have x : CylinderDarts.flip k (rot n) d ≠ slot s false := by
    intro eq
    apply b
    simpa only [CylinderDarts.flip_flip,reverse,Bool.not_false] using
      congrArg (CylinderDarts.flip k (rot n)) eq
  have y : CylinderDarts.flip k (rot n) d ≠ slot s true := by
    intro eq
    apply a
    simpa only [CylinderDarts.flip_flip,reverse,Bool.not_true] using
      congrArg (CylinderDarts.flip k (rot n)) eq
  rw [exchange,Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne x y]

theorem unchanged {d : D k n} (a : d ≠ slot s false) (b : d ≠ slot s true) :
    origin (· ∈ insert s A) d = origin (· ∈ A) d := by
  by_cases old : ∃ t, changed (· ∈ A) d t
  · obtain ⟨⟨t,c⟩,ht,rfl⟩ := old
    exact (moved _ t c (Finset.mem_insert_of_mem (show t ∈ A from ht))).trans
      (moved _ t c ht).symm
  rw [(fixed _ old).1]
  apply (fixed _ _).1
  rintro ⟨⟨t,c⟩,ht,eq⟩
  rcases Finset.mem_insert.mp ht with same | mem
  · change t = s at same
    subst t
    cases c
    · exact a eq.symm
    · exact b eq.symm
  · exact old ⟨(t,c),mem,eq⟩

include h hs in
theorem advance :
    ∃ (R' : Map k n) (e' : D k n ≃ R'.D), Realized (insert s A) R' e' := by
  let d := e (slot s false)
  have corners := distinct h s hs
  have absent : ¬ (rotationPrimalGraph R).Adj
      (TriangularFlip.corner R d 2) (TriangularFlip.corner R d 3) := by
    dsimp only [d]
    rw [ends h s hs]
    rintro ⟨x,u,v⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [h.rev,h.src] at v
    rw [h.src] at u
    exact fresh A s hs y u v
  let R' := TriangularFlip.flipped R d h.sphere corners
  refine ⟨R',(exchange s).trans e,TriangularFlip.flipped_spherical R d h.sphere corners,
    TriangularFlipSimplicity.simple R d h.sphere corners h.simple absent,?_,?_,?_⟩
  · intro x
    change TriangularFlip.flipLabel R (e (slot s false)) (e (exchange s x)) = _
    rw [TriangularFlip.flipLabel_eq _ _ h.sphere corners,ends h s hs,h.rev,reverse,
      Bool.not_false]
    have ne : slot s false ≠ slot s true := fun same => Bool.false_ne_true (unique same).2
    have mem : s ∈ insert s A := Finset.mem_insert_self _ _
    by_cases a : x = slot s false
    · subst x
      rw [exchange,Equiv.swap_apply_left,ite_eq_right (e.injective.ne ne.symm),
        ite_eq_left rfl,moved _ _ _ mem]
      rfl
    by_cases b : x = slot s true
    · subst x
      rw [exchange,Equiv.swap_apply_right,ite_eq_left rfl,moved _ _ _ mem]
      rfl
    rw [exchange,Equiv.swap_apply_of_ne_of_ne a b,ite_eq_right (e.injective.ne a),
      ite_eq_right (e.injective.ne b),h.src,unchanged s a b]
  · intro x
    change R.alpha (e (exchange s x)) = e (exchange s (CylinderDarts.flip k (rot n) x))
    rw [h.rev,exchange_rev]
  · intro x outside
    have off := outside s (Finset.mem_insert_self _ _)
    have away : e x ∉ Set.range (TriangularFlip.chart R d) := by
      rintro ⟨i,hi⟩
      obtain ⟨y,hy,he⟩ := within h s hs i
      exact off (e.injective (he.trans hi) ▸ hy)
    change (TriangularFlip.flipped R d h.sphere corners).phi (e (exchange s x)) =
      e (exchange s (face k x))
    rw [TriangularFlip.flipped_phi,exchange_away s off,
      exchange_away s (d := face k x) off]
    exact (TriangularFlip.flippedFace_away R d h.sphere corners (e x) away).trans
      (h.face x (fun t ht => outside t (Finset.mem_insert_of_mem ht)))

theorem realize (S : Finset (Site k n)) :
    ∃ (R : Map k n) (e : D k n ≃ R.D), Realized S R e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,_,start⟩
  | @insert s S hs ih =>
    obtain ⟨_,_,p⟩ := ih
    exact advance p s hs

include h in
theorem witness (even : (n + 5) % 2 = 0) :
    Nonempty ((rotationPrimalGraph R).Coloring Color) := by
  refine transport (· ∈ A) even R (Equiv.refl _) e.symm ?_ ?_
  · intro d
    simpa using h.src (e.symm d)
  · intro d
    rw [Equiv.symm_apply_eq]
    simpa using h.rev (e.symm d)

def column (k l : ℕ) := Finset.univ.filter (strip (k := k) l)

theorem measured {l : ℕ} {S : Map k 1} {f : D k 1 ≃ S.D}
    (real : Realized (column k l) S f) (v : V k 1) :
    EulerianSphere.degree S v = degree l v := by
  have same : (· ∈ column k l) = strip (k := k) l := by
    funext x
    simp [column]
  have eq : S.dartsAt v = (Finset.univ.filter fun d => origin (strip l) d = v).map
      f.toEmbedding := by
    ext x
    obtain ⟨d,rfl⟩ := f.surjective x
    simp [RotationSystem.dartsAt,real.src,same]
  rw [EulerianSphere.degree,eq,Finset.card_map,degree]

theorem five_six (k : ℕ) :
    ∃ R : Map k 1, EulerianSphere.Geometry R ∧ NativeSimpleCore.Simple R ∧
      Nonempty ((rotationPrimalGraph R).Coloring Color) ∧
      ∀ v, EulerianSphere.degree R v = 5 ∨ EulerianSphere.degree R v = 6 := by
  obtain ⟨R,e,g⟩ := realize (column k k)
  exact ⟨R,g.sphere,g.simple,witness g rfl,fun v => by rw [measured g]; exact full v⟩

end
end FourColor.HingeCylinder
