import MettapediaFourColor.FacialComponentBoundary
import MettapediaFourColor.KempeBoundaryOrder

/-!
# One extra boundary port preserves actual complementary separation

An exterior has one more boundary port than an actual facial collar.
Each noninitial port sees the two neighbouring collar positions. Four
selected endpoints omit at least one of five interior port positions;
deleting that unused position gives four distinct ordered collar arms.
The arms have length at most one and use no other exterior vertex.
Thus complementary components of one complete colouring remain jointly
noncrossing. The collar width is arbitrary and at least five.
-/
namespace FourColor.SingleExtraPortSeparation

open SimpleGraph Color
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

def drop (large : 5 ≤ n) (omitted : Fin 5) (q : Fin (n + 1)) : Fin n :=
  ⟨if q.val < omitted.val + 1 then q.val else q.val - 1,by
    have := omitted.isLt
    have := q.isLt
    split_ifs <;> omega⟩

theorem drop_strict (large : 5 ≤ n) (o : Fin 5) (u v : Fin (n + 1))
    (_hu : u.val ≠ o.val + 1) (hv : v.val ≠ o.val + 1) (before : u < v) :
    drop large o u < drop large o v := by
  change (if u.val < o.val + 1 then u.val else u.val - 1) <
    (if v.val < o.val + 1 then v.val else v.val - 1)
  split_ifs <;> omega

theorem missing (u x v y : Fin (n + 1)) : ∃ o : Fin 5,
    u.val ≠ o.val + 1 ∧ x.val ≠ o.val + 1 ∧
    v.val ≠ o.val + 1 ∧ y.val ≠ o.val + 1 := by
  by_contra absent
  push Not at absent
  have a := absent 0
  have b := absent 1
  have c := absent 2
  have d := absent 3
  have e := absent 4
  norm_num at a b c d e
  omega

variable {V E W : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : SimpleGraph W} {J : SimpleGraph E} {data : Data G}

structure Reading (H : SimpleGraph W) (J : SimpleGraph E) (data : Data G) (n : ℕ) where
  large : 5 ≤ n
  collar : FacialComponentBoundary.Collar J data n
  read : H →g J
  port : Fin (n + 1) → W
  first : read (port 0) = collar.port ⟨0,by have := large; omega⟩
  inner : ∀ i : Fin n, 0 < i.val → ∀ w, collar.port i ≠ read w
  before : ∀ q : Fin (n + 1), 0 < q.val → (bound : q.val < n) →
    J.Adj (collar.port ⟨q.val,bound⟩) (read (port q))
  after : ∀ q : Fin (n + 1), (positive : 0 < q.val) →
    J.Adj (collar.port ⟨q.val - 1,by have := q.isLt; omega⟩) (read (port q))

namespace Reading
variable (r : Reading H J data n)

private theorem options (o : Fin 5) (q : Fin (n + 1)) (avoids : q.val ≠ o.val + 1) :
    r.collar.port (drop r.large o q) = r.read (r.port q) ∨
      (0 < (drop r.large o q).val ∧
        J.Adj (r.collar.port (drop r.large o q)) (r.read (r.port q))) := by
  by_cases zero : q.val = 0
  · have atZero : q = 0 := Fin.ext zero
    subst q
    have index : drop r.large o 0 = ⟨0,by have := r.large; omega⟩ := by
      apply Fin.ext
      simp [drop]
    exact Or.inl (index ▸ r.first.symm)
  · have positive : 0 < q.val := by omega
    refine Or.inr ⟨?_,?_⟩
    · change 0 < if q.val < o.val + 1 then q.val else q.val - 1
      split_ifs <;> omega
    · by_cases before : q.val < o.val + 1
      · have bound : q.val < n := by have := o.isLt; have := r.large; omega
        have index : drop r.large o q = ⟨q.val,bound⟩ := by
          apply Fin.ext
          simp only [drop,Fin.val_mk,ite_eq_left before]
        rw [index]
        exact r.before q positive bound
      · have index : drop r.large o q = ⟨q.val - 1,by have := q.isLt; omega⟩ := by
          apply Fin.ext
          simp only [drop,Fin.val_mk,ite_eq_right before]
        rw [index]
        exact r.after q positive

private theorem arm (o : Fin 5) (q : Fin (n + 1)) (avoids : q.val ≠ o.val + 1) :
    ∃ p : J.Walk (r.collar.port (drop r.large o q)) (r.read (r.port q)),
      ∀ z ∈ p.support, z = r.read (r.port q) ∨
        (0 < (drop r.large o q).val ∧ z = r.collar.port (drop r.large o q)) := by
  rcases r.options o q avoids with same | ⟨inner,edge⟩
  · rw [same]
    refine ⟨.nil,?_⟩
    intro z member
    exact Or.inl (by simpa only [Walk.support_nil,List.mem_singleton] using member)
  · refine ⟨.cons edge .nil,?_⟩
    intro z member
    change z ∈ [r.collar.port (drop r.large o q),r.read (r.port q)] at member
    rcases List.mem_cons.mp member with same | same
    · exact Or.inr ⟨inner,same⟩
    · exact Or.inl (List.mem_singleton.mp same)

private def Support (o : Fin 5) {u v : Fin (n + 1)} (p : H.Walk (r.port u) (r.port v))
    (z : E) : Prop :=
  (∃ w ∈ p.support, z = r.read w) ∨
    (0 < (drop r.large o u).val ∧ z = r.collar.port (drop r.large o u)) ∨
    (0 < (drop r.large o v).val ∧ z = r.collar.port (drop r.large o v))

private theorem augment (o : Fin 5) {u v : Fin (n + 1)}
    (hu : u.val ≠ o.val + 1) (hv : v.val ≠ o.val + 1)
    (p : H.Walk (r.port u) (r.port v)) :
    ∃ P : J.Walk (r.collar.port (drop r.large o u)) (r.collar.port (drop r.large o v)),
      ∀ z ∈ P.support, r.Support o p z := by
  obtain ⟨A,hA⟩ := r.arm o u hu
  obtain ⟨B,hB⟩ := r.arm o v hv
  refine ⟨A.append ((p.map r.read).append B.reverse),?_⟩
  intro z member
  rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,
    Walk.support_reverse,List.mem_reverse] at member
  rcases member with member | member | member
  · rcases hA z member with same | inner
    · exact Or.inl ⟨r.port u,p.start_mem_support,same⟩
    · exact Or.inr (Or.inl inner)
  · rw [Walk.support_map] at member
    obtain ⟨w,on,same⟩ := List.mem_map.mp member
    exact Or.inl ⟨w,on,same.symm⟩
  · rcases hB z member with same | inner
    · exact Or.inl ⟨r.port v,p.end_mem_support,same⟩
    · exact Or.inr (Or.inr inner)

include r in
theorem separation (cyclic : data.IsVertexwiseCyclic) (connected : G.Connected)
    (planar : (SimpleGraphBridge.rotationHypermap data).Planar)
    (injective : Function.Injective r.read) :
    KempeBoundaryOrder.Separation (H := H) (α := Color) r.port := by
  intro C a b c d apart K L u x v y ux xv vy mu mv mx my
  obtain ⟨p,hp⟩ := FacialComponentBoundary.component_walk C a b K mu mv
  obtain ⟨q,hq⟩ := FacialComponentBoundary.component_walk C c d L mx my
  have disjoint : ∀ w ∈ q.support, w ∉ p.support := by
    intro w on other
    exact apart (C w) (C.mem_bicoloredSet_of_mem_kempeComponentSet (hp w other))
      (C.mem_bicoloredSet_of_mem_kempeComponentSet (hq w on))
  obtain ⟨o,hu,hx,hv,hy⟩ := missing u x v y
  obtain ⟨P,hP⟩ := r.augment o hu hv p
  obtain ⟨Q,hQ⟩ := r.augment o hx hy q
  have dux := drop_strict r.large o u x hu hx ux
  have dxv := drop_strict r.large o x v hx hv xv
  have dvy := drop_strict r.large o v y hv hy vy
  apply r.collar.paths cyclic connected planar
    (drop r.large o u) (drop r.large o x) (drop r.large o v) (drop r.large o y)
    dux dxv dvy P Q
  intro z on other
  rcases hP z other with ⟨w,hw,same⟩ | ⟨left,same⟩ | ⟨right,same⟩
  · rcases hQ z on with ⟨t,ht,equal⟩ | ⟨left,equal⟩ | ⟨right,equal⟩
    · exact disjoint t ht (injective (equal.symm.trans same) ▸ hw)
    · exact r.inner _ left w (equal.symm.trans same)
    · exact r.inner _ right w (equal.symm.trans same)
  · rcases hQ z on with ⟨t,ht,equal⟩ | ⟨first,equal⟩ | ⟨last,equal⟩
    · exact r.inner _ left t (same.symm.trans equal)
    · exact (ne_of_lt dux) (r.collar.port_injective (same.symm.trans equal))
    · exact (ne_of_lt (dux.trans (dxv.trans dvy)))
        (r.collar.port_injective (same.symm.trans equal))
  · rcases hQ z on with ⟨t,ht,equal⟩ | ⟨first,equal⟩ | ⟨last,equal⟩
    · exact r.inner _ right t (same.symm.trans equal)
    · exact (ne_of_lt dxv) (r.collar.port_injective (equal.symm.trans same))
    · exact (ne_of_lt dvy) (r.collar.port_injective (same.symm.trans equal))

end Reading
end
end FourColor.SingleExtraPortSeparation
